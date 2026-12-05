import Cartan.Spec.cartan_smooth_wall_even_extension
import Cartan.Lib.LipschitzSectionSmoothDescent
import Cartan.Lib.TracePlaneDifferentialFactors
import Cartan.Lib.TracePlaneMatrixLift

open scoped ContDiff Topology
open Cartan.Polar Cartan.Polar.TracePlane Asymptotics

namespace Cartan.Proof

theorem cartan_smooth_wall_even_extension : Cartan.Spec.cartan_smooth_wall_even_extension := by
  intro dim hdim restricted ⟨hsmooth, hwalls⟩
  let field := restricted ∘ fromPlane
  have hf : ContDiff ℝ ∞ field := hsmooth.comp contDiff_fromPlane
  have hs : Symmetric field := symmetric_fromPlane hwalls
  obtain ⟨bound, hlip⟩ := exists_lipschitz_representative dim
  refine ⟨field ∘ representative dim, ?_, ?_, ?_⟩
  · apply contDiff_comp_of_invariant_differentials (representative dim) hlip.continuous _
      generator contDiff_generator (contDiff_lifted_generator dim)
      (fun input => ContDiff ℝ ∞ input ∧ Symmetric input) (fun _ h => h.1.continuous)
      (fun _ h => symmetric_differential_factors h.1 h.2) ⟨hf, hs⟩
    intro point
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨(bound : ℝ), Filter.Eventually.of_forall fun other => ?_⟩
    simpa only [← dist_eq_norm] using hlip.dist_le_mul other point
  · intro rotation orthogonal point
    simp only [Function.comp_apply, representative_act]
  · intro coord
    obtain ⟨symmetry, he⟩ := representative_section hdim coord
    change field (representative dim (sectionPoint dim coord)) = _
    rw [he, hs]
    exact congrArg restricted (fromPlane_project coord)

end Cartan.Proof
