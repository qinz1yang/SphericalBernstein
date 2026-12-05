import Mathlib

noncomputable section

namespace Cartan.ClosedSubspaceLocalDifferentiability

open Set Filter
open scoped Topology

variable {Domain Range : Type*} [NormedAddCommGroup Domain] [NormedSpace ℝ Domain]
  [NormedAddCommGroup Range] [NormedSpace ℝ Range] {space : Submodule ℝ Range} {base : Domain}

theorem into_submodule (closed : IsClosed (space : Set Range)) (field : Domain → space)
    (regular : ContDiffAt ℝ 1 (fun x => (field x : Range)) base) : ContDiffAt ℝ 1 field base := by
  classical
  obtain ⟨derivative, region, neighborhood, continuous, deriv⟩ := contDiffAt_one_iff.mp regular
  have inside (x : Domain) (hx : x ∈ region) (v : Domain) : derivative x v ∈ space := by
    apply closed.mem_of_tendsto ((deriv x hx).hasLineDerivAt v).tendsto_slope_zero_right
    exact Eventually.of_forall fun step => space.smul_mem _ (space.sub_mem (field _).property (field _).property)
  let restricted (x : Domain) : Domain →L[ℝ] space :=
    if hx : x ∈ region then (derivative x).codRestrict space (inside x hx) else 0
  have agrees (x : Domain) (hx : x ∈ region) : space.subtypeL.comp (restricted x) = derivative x := by
    ext v
    simp [restricted, hx]
  refine contDiffAt_one_iff.mpr ⟨restricted, region, neighborhood, ?_, ?_⟩
  · apply Metric.continuousOn_iff.mpr
    intro x hx epsilon positive
    obtain ⟨delta, hd, control⟩ := Metric.continuousOn_iff.mp continuous x hx epsilon positive
    refine ⟨delta, hd, fun y hy near => ?_⟩
    have normEq := space.subtypeₗᵢ.norm_toContinuousLinearMap_comp (g := restricted y - restricted x)
    change ‖space.subtypeL.comp (restricted y - restricted x)‖ = _ at normEq
    rw [ContinuousLinearMap.comp_sub, agrees x hx, agrees y hy] at normEq
    simpa only [dist_eq_norm, ← normEq] using control y hy near
  · intro x hx
    rw [hasFDerivAt_iff_tendsto]
    have ambient := hasFDerivAt_iff_tendsto.mp (deriv x hx)
    rw [← agrees x hx] at ambient
    exact ambient

theorem local_restriction (closed : IsClosed (space : Set Range)) {field : Domain → Range}
    (regular : ContDiffAt ℝ 1 field base) (membership : ∀ᶠ x in 𝓝 base, field x ∈ space) :
    ∃ lift : Domain → space, ContDiffAt ℝ 1 lift base ∧
      ∀ᶠ x in 𝓝 base, (lift x : Range) = field x := by
  classical
  let lift (x : Domain) : space := if hx : field x ∈ space then ⟨field x, hx⟩ else 0
  have eq : (fun x => (lift x : Range)) =ᶠ[𝓝 base] field := membership.mono fun x hx => by simp [lift, hx]
  exact ⟨lift, into_submodule closed lift (regular.congr_of_eventuallyEq eq), eq⟩

end Cartan.ClosedSubspaceLocalDifferentiability
