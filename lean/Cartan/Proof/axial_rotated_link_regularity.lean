import Cartan.Spec.axial_rotated_link_regularity
import Cartan.Lib.AxialFoldedSubmersion
import Cartan.Lib.AxialReflectedDefiningPair
import Cartan.Lib.RoundSubmersionFiberPatch

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.AxialMeridianStretch Cartan.AxialMeridianLiftSet

theorem axial_rotated_link_regularity : Cartan.Spec.axial_rotated_link_regularity := by
  intro dim hd law surface normal reflected target member
  obtain ⟨unitPoint, ⟨point, hp, height, direction, hu, he⟩, rfl⟩ := member
  obtain ⟨field, smooth, fiber, full, even⟩ := AxialReflectedDefiningPair.reflectedPair reflected hp
  let arg := forward dim point
  let equation := field ∘ recover dim
  have hv : valid (factor dim)⁻¹ arg.1 := forward_valid hd point
  have nearValid : ∀ᶠ pos in 𝓝 arg, valid (factor dim)⁻¹ pos.1 := valid_open.mem_nhds hv
  have recoverAt : recover dim arg = point := recover_forward hd point
  have recoverTend := (recover_smooth hv).continuousAt.tendsto
  rw [recoverAt] at recoverTend
  have meridianSmooth : ∀ᶠ pos in 𝓝 arg, ContDiffAt ℝ ∞ equation pos := by
    filter_upwards [nearValid, recoverTend.eventually smooth] with pos hvalid hs
    exact hs.comp pos (recover_smooth hvalid)
  have meridianFull : Function.Surjective (fderiv ℝ equation arg) := by
    apply AxialFoldedSubmersion.full_of_section ((forward_smooth hd).differentiable (by simp) point)
      (meridianSmooth.self_of_nhds.differentiableAt (by simp)) _ full
    exact Eventually.of_forall fun pos => congrArg field (recover_forward hd pos)
  have meridianEven (hz : arg.1 = 0) : ∀ᶠ pos in 𝓝 arg, equation (-pos.1, pos.2) = equation pos := by
    filter_upwards [recoverTend.eventually (even (forward_first_zero hd hz))] with pos hpos
    simpa only [equation, Function.comp_apply, recover_mirror] using hpos
  have hnonnegative := forward_nonneg hd height
  obtain ⟨targetSmooth, targetFull⟩ := AxialFoldedSubmersion.fold_pair law hnonnegative hu
    meridianSmooth meridianFull meridianEven
  have atTarget : fold dim (sectionMap direction arg) = arg := by
    rw [fold_section hu, abs_of_nonneg hnonnegative]
  have tend := (fold_continuous dim).tendsto (sectionMap direction arg)
  rw [atTarget] at tend
  have atZero : (equation ∘ fold dim) (sectionMap direction arg) = 0 := by
    simp only [Function.comp_apply, atTarget, equation, recoverAt]
    exact fiber.self_of_nhds.mp hp
  rw [he, liftPoint_section hd]
  apply patchAtSubmersionFiber (constraint := equation ∘ fold dim) (by simp [Module.finrank_prod])
    targetSmooth _ targetFull
  filter_upwards [tend.eventually nearValid, (recoverTend.comp tend).eventually fiber] with pos hvalid hf
  rw [atZero, AxialMeridianLiftSet.membership hd hu hvalid]
  exact hf

end Cartan.Proof
