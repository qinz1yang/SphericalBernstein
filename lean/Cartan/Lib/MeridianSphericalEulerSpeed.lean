import Cartan.Lib.MeridianReparametrizationIdentity
import Cartan.Lib.FoldedMeridianCofactor
import Cartan.Lib.DefiningFunctionMeanTrace
import Cartan.Lib.BindingTraceCofactorChange

noncomputable section

open Function Filter Set Submodule
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.MeridianSphericalEulerSpeed

open PlaneParametricEulerEquation PhysicalMeridianEulerEquation MeridianReparametrizationIdentity

theorem unit_derivative {Source : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source]
    {field : Source → Point} {site : Source} (smooth : DifferentiableAt ℝ field site)
    (sphere : ∀ᶠ loc in 𝓝 site, ‖field loc‖ = 1) (step : Source) :
    ⟪fderiv ℝ field site step, field site⟫_ℝ = 0 := by
  have equal : (fun loc => ⟪field loc, field loc⟫_ℝ) =ᶠ[𝓝 site] fun _ => (1 : ℝ) := by
    filter_upwards [sphere] with loc unit; simp [unit]
  have value := congrArg (fun linear : Source →L[ℝ] ℝ => linear step) equal.fderiv_eq
  rw [fderiv_inner_apply ℝ smooth smooth, fderiv_fun_const] at value
  change ⟪field site, fderiv ℝ field site step⟫_ℝ + ⟪fderiv ℝ field site step, field site⟫_ℝ = 0 at value
  rw [real_inner_comm (field site)] at value
  rw [real_inner_comm]
  linarith

theorem residual_speed (dim : ℕ) {physical : Field Point} {site : Plane} {velocity : Point}
    (smooth : ContDiffAt ℝ ∞ (uncurry physical) site)
    (sphere : ∀ᶠ loc in 𝓝 site, ‖uncurry physical loc‖ = 1)
    (rank : ∀ᶠ loc in 𝓝 site, LinearIndependent ℝ (fun index : Fin 2 => tangent (uncurry physical) index loc))
    (axial : 0 < physical site.1 site.2 2) (gaps : ∀ index, 0 < gap (physical site.1 site.2).ofLp index)
    (onSphere : ⟪velocity, uncurry physical site⟫_ℝ = 0) :
    residual (meridianArea dim) (uncurry physical) site velocity =
      -(physicalGeometry dim physical site.1 site.2).density *
        ⟪velocity, compactNormal physical site.1 site.2⟫_ℝ * (physicalGeometry dim physical site.1 site.2).trace := by
  let field := uncurry physical
  let frame := fun index : Fin 2 => tangent field index site
  let normal := uncurry (compactNormal physical)
  let geom := physicalGeometry dim physical site.1 site.2
  have regular : ContDiffAt ℝ 2 field site := smooth.of_le (by simp)
  have columns (index : Fin 2) : derivAxis index physical site.1 site.2 = frame index :=
    PhysicalChamberJets.axis_eq_fderiv (smooth.differentiableAt (by simp)) index
  have independent : LinearIndependent ℝ frame := rank.self_of_nhds
  have physicalRank : LinearIndependent ℝ (fun index => derivAxis index physical site.1 site.2) := by
    simpa only [columns] using independent
  have radiusPerp (index : Fin 2) : ⟪frame index, field site⟫_ℝ = 0 :=
    unit_derivative (smooth.differentiableAt (by simp)) sphere (axis index)
  have extended : LinearIndependent ℝ (Fin.cons (α := fun _ : Fin 3 => Point) (field site) frame) := by
    apply independent.finCons
    have orth : span ℝ (range frame) ≤ (ℝ ∙ field site)ᗮ := by
      apply span_le.mpr; rintro _ ⟨index,rfl⟩
      exact mem_orthogonal_singleton_iff_inner_left.mpr (radiusPerp index)
    intro member
    have bad := mem_orthogonal_singleton_iff_inner_left.mp (orth member)
    rw [real_inner_self_eq_norm_sq, show ‖field site‖ = 1 from sphere.self_of_nhds] at bad
    norm_num at bad
  have nonzero : FoldedMeridianCofactor.areaNormal (field site) (derivAxis 0 physical site.1 site.2)
      (derivAxis 1 physical site.1 site.2) ≠ 0 := by
    change BindingTraceCofactorChange.raw _ _ _ ≠ 0
    rw [columns, columns, BindingTraceCofactorChange.raw_eq_neg, neg_ne_zero]
    apply RoundPatchNormalLine.cofactor_ne_zero
    convert extended using 1
    congr 1; funext index; fin_cases index <;> rfl
  have normalUnit : ‖normal site‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) nonzero
  have ns : DifferentiableAt ℝ normal site :=
    (FoldedRoundSectionRegularity.direction_smooth (FoldedMeridianCofactor.area_smooth smooth
      (FoldedRoundSectionRegularity.partial_smooth smooth 0) (FoldedRoundSectionRegularity.partial_smooth smooth 1)) nonzero).differentiableAt (by simp)
  have perpendicular := PhysicalSectionRayDifferential.compact_perp physical site.1 site.2
  have framePerp (index : Fin 2) : ⟪frame index, normal site⟫_ℝ = 0 := columns index ▸ perpendicular.2 index
  have positive : 0 < geom.metric.det := (Matrix.posDef_gram_iff_linearIndependent.mpr physicalRank).det_pos
  have areaReg := (area_regular dim (blade_nonzero regular physicalRank)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have flux (index : Fin 2) : (fun loc => coefficient (meridianArea dim) field (slot index) loc (normal loc)) =ᶠ[𝓝 site] fun _ => (0 : ℝ) := by
    filter_upwards [rank, regular.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)] with loc ind diff
    apply coefficient_perp dim field loc index _ ind
    intro col
    rw [real_inner_comm, show tangent field col loc = derivAxis col physical loc.1 loc.2 from
      (PhysicalChamberJets.axis_eq_fderiv (field := physical) (diff.differentiableAt (by decide)) col).symm]
    exact (PhysicalSectionRayDifferential.compact_perp physical loc.1 loc.2).2 col
  have vanishes (index : Fin 2) : tangent (fun loc => coefficient (meridianArea dim) field (slot index) loc (normal loc)) index site = 0 := by
    rw [tangent, (flux index).fderiv_eq, fderiv_fun_const]; rfl
  have decomp := rate_divergence regular areaReg ns
  have rate := PhysicalMeridianVariationTrace.normal_speed_trace (speed := compactNormal physical) (amount := fun _ => (1 : ℝ)) dim regular ns
    (Eventually.of_forall fun _ => (one_smul ℝ _).symm) positive axial.ne' (fun index => (gaps index).ne')
  have ident := (rate_eq_variation (velocity := compactNormal physical) dim regular physicalRank ns).trans rate
  change fderiv ℝ (meridianArea dim) (jet field site) (jet normal site) = -1 * geom.density * geom.trace at ident
  rw [decomp] at ident
  have firstZero := vanishes 0
  have secondZero := vanishes 1
  change tangent (fun loc => coefficient (meridianArea dim) field firstIn loc (normal loc)) 0 site = 0 at firstZero
  change tangent (fun loc => coefficient (meridianArea dim) field secondIn loc (normal loc)) 1 site = 0 at secondZero
  rw [firstZero, secondZero, add_zero, add_zero] at ident
  have expansion := Round.frame_decomposition' (m := 2) (N := 4) (by decide) frame independent (field site) (normal site)
    sphere.self_of_nhds normalUnit perpendicular.1 radiusPerp framePerp velocity
  rw [onSphere, zero_smul, add_zero] at expansion
  let form := residual (meridianArea dim) field site
  have zero (index : Fin 2) : form (frame index) = 0 := residual_tangent dim index regular rank
  change form (normal site) = _ at ident
  change form velocity = -geom.density * ⟪velocity, normal site⟫_ℝ * geom.trace
  conv_lhs => rw [expansion, map_add, map_sum, map_smul]
  simp only [map_smul, zero, ident, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
  ring

end Cartan.MeridianSphericalEulerSpeed
