import Cartan.Lib.EmbeddedPatchGerms
import Cartan.Lib.SphericalPatchMeanPairings
import Cartan.Lib.RoundCodimensionTwoTrace

noncomputable section

open Set Filter Topology Cartan.Round Cartan.EmbeddedPatchGerms Cartan.SphericalPatchMeanPairings
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.SphericalMeanOnOverlaps

variable {dim amb : ℕ} {surface : Set (Space amb)} {point : Space amb}

theorem jets_of_surface_equation {patch : Patch dim amb} (atPatch : patch.At surface point)
    {equation : Space amb → ℝ} (smooth : ∀ᶠ coord in 𝓝 point, ContDiffAt ℝ ∞ equation coord)
    (vanishes : ∀ᶠ coord in 𝓝[surface] point, equation coord = 0) :
    (∀ idx, fderiv ℝ equation point (first patch.chart patch.base idx) = 0) ∧
    ∀ row col, fderiv ℝ equation point (second patch.chart patch.base row col) +
      fderiv ℝ (fderiv ℝ equation) point (first patch.chart patch.base row) (first patch.chart patch.base col) = 0 := by
  obtain ⟨rfl, domain, inside, param⟩ := atPatch
  have near := chart_tendstoWithin param inside
  have nearSmooth := ((param.2.1.contDiffAt (param.1.mem_nhds inside)).continuousAt.tendsto).eventually smooth
  have nearDomain : ∀ᶠ coord in 𝓝 patch.base, coord ∈ domain := param.1.mem_nhds inside
  obtain ⟨small, sub, opened, mem⟩ := mem_nhds_iff.mp
    (nearDomain.and (nearSmooth.and (near.eventually vanishes)))
  exact chart_level_jets opened mem (param.2.1.mono (fun coord hc => (sub hc).1))
    (fun coord hc => (sub hc).2.1) (fun coord hc => (sub hc).2.2)

theorem conormal_transfer {left right : Patch dim amb} (atLeft : left.At surface point)
    (atRight : right.At surface point) {vec : Space amb}
    (perp : ∀ idx, ⟪first left.chart left.base idx, vec⟫_ℝ = 0) :
    ∀ idx, ⟪first right.chart right.base idx, vec⟫_ℝ = 0 := by
  obtain ⟨baseEq, domain, inside, param⟩ := atLeft
  obtain ⟨equation, smooth, vanishes, differential⟩ := conormal_equation param inside vec perp
  rw [baseEq] at smooth vanishes differential
  intro idx
  rw [← differential]
  exact (jets_of_surface_equation atRight smooth vanishes).1 idx

section Sphere

variable {carrier : Set (Space (dim + 2))} {pos : Space (dim + 2)}

theorem mean_from_equation {patch : Patch dim (dim + 2)} (atPatch : patch.At carrier pos)
    (unit : ∀ coord ∈ carrier, ‖coord‖ = 1) {normal : Space (dim + 2)} (hn : NormalAt patch normal)
    {equation : Space (dim + 2) → ℝ} (smooth : ∀ᶠ coord in 𝓝 pos, ContDiffAt ℝ ∞ equation coord)
    (vanishes : ∀ᶠ coord in 𝓝[carrier] pos, equation coord = 0)
    (differential : ∀ vec, fderiv ℝ equation pos vec = ⟪vec, normal⟫_ℝ) :
    ⟪patchSphericalMeanVector patch, normal⟫_ℝ = -∑ idx : Fin (dim + 2),
      let vec := axis idx - ⟪axis idx, pos⟫_ℝ • pos - ⟪axis idx, normal⟫_ℝ • normal
      fderiv ℝ (fderiv ℝ equation) pos vec vec := by
  have jets := jets_of_surface_equation atPatch smooth vanishes
  have radial := (sphere_jets unit atPatch).1
  have rr : ⟪pos, pos⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, unit _ (at_mem atPatch), one_pow]
  have nn : ⟪normal, normal⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn.1, one_pow]
  have rn : ⟪pos, normal⟫_ℝ = 0 := atPatch.1 ▸ hn.2.1
  obtain ⟨_, domain, inside, param⟩ := atPatch
  let tangent := first patch.chart patch.base
  have independent : LinearIndependent ℝ tangent := by
    change LinearIndependent ℝ ((fderiv ℝ patch.chart patch.base).toLinearMap ∘ axis)
    apply LinearIndependent.map' _ _ (LinearMap.ker_eq_bot.mpr (param.2.2.1 _ inside))
    have axisEq : axis = (EuclideanSpace.basisFun (Fin dim) ℝ : Fin dim → Space dim) :=
      funext fun idx => (EuclideanSpace.basisFun_apply (Fin dim) ℝ idx).symm
    rw [axisEq]; exact (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.linearIndependent
  let form := (fderiv ℝ (fderiv ℝ equation) pos).toLinearMap₁₂
  have frame := codimensionTwo_frame_trace tangent pos normal form independent rr nn rn radial hn.2.2
  have entries (row col : Fin dim) : secondForm patch.chart patch.base normal row col =
      - form (tangent row) (tangent col) := by
    change ⟪second patch.chart patch.base row col, normal⟫_ℝ = _
    rw [← differential]
    exact eq_neg_of_add_eq_zero_left (jets.2 row col)
  rw [mean_pairing hn]
  change mean patch.chart patch.base normal = -∑ idx : Fin (dim + 2),
    let vec := axis idx - ⟪axis idx, pos⟫_ℝ • pos - ⟪axis idx, normal⟫_ℝ • normal
    form vec vec
  rw [frame]
  simp only [mean, shape, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entries, mul_neg, Finset.sum_neg_distrib]
  rfl

theorem mean_agrees {left right : Patch dim (dim + 2)} (unit : ∀ coord ∈ carrier, ‖coord‖ = 1)
    (atLeft : left.At carrier pos) (atRight : right.At carrier pos) :
    patchSphericalMeanVector left = patchSphericalMeanVector right := by
  let diff := patchSphericalMeanVector left - patchSphericalMeanVector right
  by_contra ne
  have posNorm : 0 < ‖diff‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let normal := ‖diff‖⁻¹ • diff
  have perpRight := conormal_transfer atRight atLeft (mean_perp_tangent unit atRight)
  have perp (idx) : ⟪first left.chart left.base idx, normal⟫_ℝ = 0 := by
    simp only [normal, diff, real_inner_smul_right, inner_sub_right, mean_perp_tangent unit atLeft,
      perpRight, sub_self, mul_zero]
  have unitNormal : ‖normal‖ = 1 := by simp [normal, norm_smul, posNorm.ne']
  have radial : ⟪pos, normal⟫_ℝ = 0 := by
    simp only [normal, diff, real_inner_smul_right, inner_sub_right, mean_perp_radial unit atLeft,
      mean_perp_radial unit atRight, sub_self, mul_zero]
  have hnLeft : NormalAt left normal := ⟨unitNormal, atLeft.1.symm ▸ radial, perp⟩
  have hnRight : NormalAt right normal := ⟨unitNormal, atRight.1.symm ▸ radial, conormal_transfer atLeft atRight perp⟩
  obtain ⟨baseEq, domain, inside, param⟩ := atLeft
  obtain ⟨equation, smooth, vanishes, derivative⟩ := conormal_equation param inside normal perp
  rw [baseEq] at smooth vanishes derivative
  have obs := (mean_from_equation (show left.At carrier pos from ⟨baseEq, domain, inside, param⟩)
    unit hnLeft smooth vanishes derivative).trans (mean_from_equation atRight unit hnRight smooth vanishes derivative).symm
  have zero : ⟪diff, normal⟫_ℝ = 0 := by simp only [diff, inner_sub_left, obs, sub_self]
  change ⟪diff, ‖diff‖⁻¹ • diff⟫_ℝ = 0 at zero
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at zero
  exact (mul_pos (inv_pos.mpr posNorm) (sq_pos_of_pos posNorm)).ne' zero

theorem continuous_chosen_mean (unit : ∀ coord ∈ carrier, ‖coord‖ = 1) (reg : Regular dim carrier) :
    ContinuousOn (fun pos => patchSphericalMeanVector (patchAt dim carrier pos)) carrier := by
  intro pos inCarrier
  obtain ⟨patch, atPatch⟩ := reg pos inCarrier
  obtain ⟨rfl, domain, inside, param⟩ := atPatch
  obtain ⟨recover, smooth, recoverBase, recEq⟩ := ambient_coordinates param inside
  let rep := fun coord => patchSphericalMeanVector (⟨patch.chart, coord⟩ : Patch dim (dim + 2))
  have repSmooth : ContDiffAt ℝ ∞ rep patch.base :=
    smooth_chart_vector (param.2.1.contDiffAt (param.1.mem_nhds inside)) (param.2.2.1 _ inside)
  have cont : ContinuousAt (rep ∘ recover) (patch.chart patch.base) :=
    ((recoverBase.symm ▸ repSmooth : ContDiffAt ℝ ∞ rep (recover (patch.chart patch.base))).comp _
      smooth.self_of_nhds).continuousAt
  have near : ∀ᶠ coord in 𝓝 (patch.chart patch.base), recover coord ∈ domain :=
    smooth.self_of_nhds.continuousAt.preimage_mem_nhds (param.1.mem_nhds (recoverBase.symm ▸ inside))
  have agree : (fun coord => patchSphericalMeanVector (patchAt dim carrier coord)) =ᶠ[𝓝[carrier] patch.chart patch.base]
      rep ∘ recover := by
    filter_upwards [recEq, self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with coord heq hc hd
    exact mean_agrees unit (chosen_at reg hc)
      (show (⟨patch.chart, recover coord⟩ : Patch dim (dim + 2)).At carrier coord from ⟨heq, domain, hd, param⟩)
  exact cont.continuousWithinAt.congr_of_eventuallyEq agree (agree.eq_of_nhdsWithin inCarrier)

end Sphere
end Cartan.SphericalMeanOnOverlaps
