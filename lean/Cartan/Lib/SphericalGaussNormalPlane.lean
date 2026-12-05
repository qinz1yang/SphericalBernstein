import Cartan.Lib.PhysicalDistanceBochnerForms

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.SphericalGaussNormalPlane

variable {dim amb : ℕ} {surface : Set (Vec amb)} {point : Vec amb}

theorem tangent_rank (charts : IsEuclideanSubmanifold (E := Vec dim) 2 surface)
    (member : point ∈ surface) : Module.finrank ℝ (tangentSpaceT surface point) = dim := by
  obtain ⟨source, target, chart, inside, param⟩ := charts.exists_localParametrization member
  obtain ⟨coord, hcoord, rfl⟩ := param.image_eq.symm.subset (show point ∈ target ∩ surface from ⟨inside, member⟩)
  rw [tangent_basics.1 dim amb 2 surface source target chart (by decide) param coord hcoord,
    LinearMap.finrank_range_of_inj (param.injective_fderiv hcoord)]
  simp [Vec]

theorem radial_normal (unit : ∀ pos ∈ surface, ‖pos‖ = 1) (pos : Vec amb) :
    pos ∈ (tangentSpaceT surface pos)ᗮ := by
  intro vec member
  change vec ∈ Submodule.span ℝ _ at member
  refine Submodule.span_induction (p := fun vel _ => ⟪vel, pos⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ first second => by simp [inner_add_left, first, second])
    (fun scalar _ _ equal => by simp [real_inner_smul_left, equal]) member
  rintro vel ⟨curve, _, maps, origin, derivative⟩
  have equal : (fun time => ⟪curve time, curve time⟫_ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with time inside
    rw [real_inner_self_eq_norm_sq, unit _ (maps inside), one_pow]
  have zero := ((derivative.inner ℝ derivative).congr_of_eventuallyEq equal.symm).unique (hasDerivAt_const (0 : ℝ) 1)
  rw [origin, real_inner_comm pos vel] at zero
  linarith [real_inner_comm vel pos]

theorem radial_second (charts : IsEuclideanSubmanifold (E := Vec dim) 2 surface)
    (unit : ∀ pos ∈ surface, ‖pos‖ = 1) (member : point ∈ surface)
    {left right : Vec amb} (hl : left ∈ tangentSpaceT surface point) (hr : right ∈ tangentSpaceT surface point) :
    ⟪point, secondFundamentalFormT surface point left right⟫_ℝ = -⟪left, right⟫_ℝ := by
  have equal := (second_fundamental_form_coreT dim amb surface charts).2.2 id point member
    differentiableAt_id (fun pos _ vec hv => ((tangentSpaceT surface pos).mem_orthogonal' pos).mp
      (radial_normal unit pos) vec hv) left hl right hr
  simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq] at equal
  linarith [real_inner_comm right left]

variable {space : Submodule ℝ (Vec amb)} {radial ray value : Vec amb}

private theorem plane_parseval (rank : Module.finrank ℝ space = 2)
    (first second vector : space) (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (orth : ⟪first, second⟫_ℝ = 0) :
    ⟪first, vector⟫_ℝ ^ 2 + ⟪second, vector⟫_ℝ ^ 2 = ‖vector‖ ^ 2 := by
  let pair : Fin 2 → space := ![first, second]
  have ortho : Orthonormal ℝ pair := by
    rw [orthonormal_iff_ite]
    intro row col
    fin_cases row <;> fin_cases col <;> simp [pair, hfirst, hsecond, orth]
    exact (real_inner_comm _ _).trans orth
  have card : Fintype.card (Fin 2) = Module.finrank ℝ space := by simp [rank]
  let basis := OrthonormalBasis.mk ortho (ortho.linearIndependent.span_eq_top_of_card_eq_finrank card).ge
  simpa [basis, Fin.sum_univ_two, OrthonormalBasis.coe_mk, pair] using basis.sum_sq_inner_right vector

theorem normal_bound (rank : Module.finrank ℝ spaceᗮ = 2) (radialMem : radial ∈ spaceᗮ)
    (radialUnit : ‖radial‖ = 1) (rayUnit : ‖ray‖ = 1) (cross : ⟪radial, ray⟫_ℝ = 0)
    (small : ‖space.starProjection ray‖ ^ 2 ≤ (1 / 2000 : ℝ) ^ 2) (normal : value ∈ spaceᗮ) :
    ‖value‖ ^ 2 ≤ ⟪radial, value⟫_ℝ ^ 2 + (5 / 4 : ℝ) * ⟪ray, value⟫_ℝ ^ 2 := by
  let slope := space.starProjection ray
  let perp := ray - slope
  have hs : slope ∈ space := Submodule.starProjection_apply_mem ..
  have hp : perp ∈ spaceᗮ := (space.mem_orthogonal' _).mpr (space.starProjection_inner_eq_zero ray)
  have orthSlope : ⟪ray, slope⟫_ℝ = ‖slope‖ ^ 2 := by
    have equal := space.starProjection_inner_eq_zero ray slope hs
    simpa [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, slope] using equal
  have len : ‖perp‖ ^ 2 = 1 - ‖slope‖ ^ 2 := by
    rw [show perp = ray - slope from rfl, norm_sub_sq_real, orthSlope, rayUnit]; ring
  change ‖slope‖ ^ 2 ≤ _ at small
  have pos : 0 < ‖perp‖ := by nlinarith [norm_nonneg perp]
  let axis := ‖perp‖⁻¹ • perp
  have axisMem : axis ∈ spaceᗮ := spaceᗮ.smul_mem _ hp
  have axisUnit : ‖axis‖ = 1 := by simp [axis, norm_smul, pos.ne']
  have orth : ⟪radial, axis⟫_ℝ = 0 := by
    simp [axis, perp, real_inner_smul_right, inner_sub_right, cross,
      space.inner_left_of_mem_orthogonal hs radialMem]
  have parse := plane_parseval rank ⟨radial, radialMem⟩ ⟨axis, axisMem⟩ ⟨value, normal⟩ radialUnit axisUnit orth
  change ⟪radial, value⟫_ℝ ^ 2 + ⟪axis, value⟫_ℝ ^ 2 = ‖value‖ ^ 2 at parse
  have component : ‖perp‖ * ⟪axis, value⟫_ℝ = ⟪ray, value⟫_ℝ := by
    simp [axis, perp, real_inner_smul_left, inner_sub_left, space.inner_right_of_mem_orthogonal hs normal,
      show ‖ray - slope‖ ≠ 0 from pos.ne']
  have lower : 1 ≤ (5 / 4 : ℝ) * ‖perp‖ ^ 2 := by linarith
  have estimate := mul_le_mul_of_nonneg_right lower (sq_nonneg ⟪axis, value⟫_ℝ)
  rw [← component, mul_pow]
  linarith only [parse, estimate]

theorem leaf_contraction (unit : ‖ray‖ = 1) (vec : Vec amb) :
    ‖vec - ⟪ray, vec⟫_ℝ • ray‖ ≤ ‖vec‖ := by
  have equal := norm_sub_sq_real vec (⟪ray, vec⟫_ℝ • ray)
  rw [norm_smul, real_inner_smul_right, real_inner_comm vec ray, Real.norm_eq_abs, unit, mul_one, sq_abs] at equal
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [real_inner_comm vec ray]
  nlinarith only [equal, sq_nonneg ⟪vec, ray⟫_ℝ]

end Cartan.SphericalGaussNormalPlane
