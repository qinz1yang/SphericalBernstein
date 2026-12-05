import Cartan.Lib.RoundHausdorffVariation
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.RoundConstraintJets
import Cartan.Lib.NormalGraphJets

noncomputable section

open Set Filter Topology Cartan.Round
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.SphericalPatchMeanPairings

variable {dim amb : ℕ} {surface : Set (Space amb)} {patch : Patch dim amb} {point : Space amb}

theorem chosen_at (reg : Regular dim surface) (mem : point ∈ surface) :
    (patchAt dim surface point).At surface point := by
  simp only [patchAt, dite_eq_left (reg point mem)]
  exact (reg point mem).choose_spec

theorem at_mem (atPatch : patch.At surface point) : point ∈ surface := by
  obtain ⟨rfl, domain, inside, _, _, _, _, region, _, eqn⟩ := atPatch
  exact ((eqn ▸ mem_image_of_mem patch.chart inside) : patch.chart patch.base ∈ surface ∩ region).1

theorem sphere_jets (unit : ∀ coord ∈ surface, ‖coord‖ = 1) (atPatch : patch.At surface point) :
    (∀ idx, ⟪first patch.chart patch.base idx, point⟫_ℝ = 0) ∧
    ∀ row col, ⟪second patch.chart patch.base row col, point⟫_ℝ = -metric patch.chart patch.base col row := by
  obtain ⟨rfl, domain, inside, opened, smooth, _, _, region, _, eqn⟩ := atPatch
  have unitChart (coord) (hc : coord ∈ domain) : ‖patch.chart coord‖ = 1 :=
    unit _ (((eqn ▸ mem_image_of_mem patch.chart hc) : patch.chart coord ∈ surface ∩ region).1)
  have jets := chart_unit_jets (ContinuousLinearMap.id ℝ (Space amb)) opened inside smooth unitChart
  exact ⟨jets.1, fun row col => eq_neg_of_add_eq_zero_left (jets.2 row col)⟩

theorem tangent_inner_of_perp (chart : Space dim → Space amb) (base : Space dim)
    (vec normal : Space amb) (perp : ∀ idx, ⟪first chart base idx, normal⟫_ℝ = 0) :
    ⟪tangentPart chart base vec, normal⟫_ℝ = 0 := by
  simp [tangentPart, sum_inner, real_inner_smul_left, perp]

theorem mean_pairing (atNormal : NormalAt patch point) :
    ⟪patchSphericalMeanVector patch, point⟫_ℝ = mean patch.chart patch.base point := by
  simp only [patchSphericalMeanVector, inner_add_left, real_inner_smul_left, atNormal.2.1,
    mul_zero, zero_add, sum_inner, inner_sub_left,
    tangent_inner_of_perp _ _ _ point atNormal.2.2, sub_zero, mean, shape,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondForm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  rw [NormalTube.metric_inv_symm patch.chart patch.base col row]

theorem mean_perp_tangent (unit : ∀ coord ∈ surface, ‖coord‖ = 1) (atPatch : patch.At surface point)
    (idx : Fin dim) : ⟪first patch.chart patch.base idx, patchSphericalMeanVector patch⟫_ℝ = 0 := by
  obtain ⟨baseEq, domain, inside, param⟩ := atPatch
  have detUnit := isUnit_iff_ne_zero.mpr (Angular.metric_det_pos (param.2.2.1 _ inside)).ne'
  have jets := sphere_jets unit (show patch.At surface point from ⟨baseEq, domain, inside, param⟩)
  have perp (vec : Space amb) : ⟪vec - tangentPart patch.chart patch.base vec, first patch.chart patch.base idx⟫_ℝ = 0 := by
    rw [inner_sub_left, NormalTube.inner_tangentPart_first _ _ detUnit, real_inner_comm vec, sub_self]
  rw [real_inner_comm]
  have radial : ⟪patch.chart patch.base, first patch.chart patch.base idx⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (baseEq.symm ▸ jets.1 idx)
  simp [patchSphericalMeanVector, inner_add_left, sum_inner, real_inner_smul_left, radial, perp]

theorem mean_perp_radial (unit : ∀ coord ∈ surface, ‖coord‖ = 1) (atPatch : patch.At surface point) :
    ⟪point, patchSphericalMeanVector patch⟫_ℝ = 0 := by
  classical
  have normPoint := unit _ (at_mem atPatch)
  have jets := sphere_jets unit atPatch
  obtain ⟨rfl, domain, inside, param⟩ := atPatch
  let gram := metric patch.chart patch.base
  have detUnit : IsUnit gram.det := isUnit_iff_ne_zero.mpr (Angular.metric_det_pos (param.2.2.1 _ inside)).ne'
  have traceEq : (∑ row, ∑ col, gram⁻¹ row col * gram col row) = (dim : ℝ) := by
    change (gram⁻¹ * gram).trace = _
    rw [Matrix.nonsing_inv_mul _ detUnit]; simp
  rw [real_inner_comm]
  simp only [patchSphericalMeanVector, inner_add_left, sum_inner, real_inner_smul_left,
    real_inner_self_eq_norm_sq, normPoint, one_pow, mul_one, inner_sub_left,
    tangent_inner_of_perp _ _ _ _ jets.1, jets.2, sub_zero, mul_neg, Finset.sum_neg_distrib]
  exact by change (dim : ℝ) + -(∑ row, ∑ col, gram⁻¹ row col * gram col row) = 0; rw [traceEq, add_neg_cancel]

theorem patch_mean_zero_of_minimal (unit : ∀ coord ∈ surface, ‖coord‖ = 1)
    (minimal : Minimal dim surface) (atPatch : patch.At surface point) : patchSphericalMeanVector patch = 0 := by
  by_contra nonzero
  let vec := patchSphericalMeanVector patch
  have pos : 0 < ‖vec‖ := norm_pos_iff.mpr nonzero
  have normal : NormalAt patch (‖vec‖⁻¹ • vec) := by
    refine ⟨by simp [norm_smul, pos.ne'], ?_, ?_⟩
    · rw [real_inner_smul_right, atPatch.1, mean_perp_radial unit atPatch, mul_zero]
    · intro idx; rw [real_inner_smul_right, mean_perp_tangent unit atPatch, mul_zero]
  have obs := (mean_pairing normal).trans (minimal point patch atPatch _ normal)
  change ⟪vec, ‖vec‖⁻¹ • vec⟫_ℝ = 0 at obs
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at obs
  exact (mul_pos (inv_pos.mpr pos) (sq_pos_of_pos pos)).ne' obs

theorem smooth_chart_vector {chart : Space dim → Space amb} {base : Space dim}
    (smooth : ContDiffAt ℝ ∞ chart base) (inj : Function.Injective (fderiv ℝ chart base)) :
    ContDiffAt ℝ ∞ (fun coord => patchSphericalMeanVector (⟨chart, coord⟩ : Patch dim amb)) base := by
  have firstSmooth (idx : Fin dim) : ContDiffAt ℝ ∞ (fun coord => first chart coord idx) base :=
    (smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have secondSmooth (row col : Fin dim) : ContDiffAt ℝ ∞ (fun coord => second chart coord row col) base :=
    ((firstSmooth col).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have inverseSmooth (row col : Fin dim) : ContDiffAt ℝ ∞ (fun coord => (metric chart coord)⁻¹ row col) base :=
    Angular.contDiffAt_coordinateInv (fun row col => (firstSmooth row).inner ℝ (firstSmooth col))
      (Angular.metric_det_pos inj).ne' row col
  simp only [patchSphericalMeanVector]
  apply ((contDiffAt_const (c := (dim : ℝ))).smul smooth).add
  apply ContDiffAt.sum; intro row _; apply ContDiffAt.sum; intro col _
  apply (inverseSmooth row col).smul ((secondSmooth row col).sub ?_)
  unfold tangentPart
  apply ContDiffAt.sum; intro idx _
  have coeff : ContDiffAt ℝ ∞ (fun coord => tangentCoeffs chart coord (second chart coord row col) idx) base := by
    unfold tangentCoeffs Matrix.mulVec dotProduct
    apply ContDiffAt.sum; intro ent _
    exact (inverseSmooth idx ent).mul ((firstSmooth ent).inner ℝ (secondSmooth row col))
  exact coeff.smul (firstSmooth idx)

end Cartan.SphericalPatchMeanPairings
