import Cartan.Spec.folded_zero_trace_endpoint_geometry
import Cartan.Lib.FoldedEndpointPatchCriterion
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.FoldedEndpointPhysicalTrace

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation

private theorem endpoint_tests (size : ℕ) (physical : Field (Vec 4)) (surface : Set (Sphere (size+1+5)))
    (image : surface = closure (FoldedEndpointOrbitClosure.samples (size+1) physical))
    (regular : FoldedEndpointOrbits.RegularMeridian physical)
    (immersion : ∀ site : ℝ × ℝ, interior site.1 site.2 → ContDiffAt ℝ ∞ (Function.uncurry physical) site ∧
      Function.Injective (fderiv ℝ (Function.uncurry physical) site))
    (trace : ∀ beta label, interior beta label → (physicalGeometry (size+1) physical beta label).trace = 0) :
    ∀ beta label, interior beta label → RoundIsometricPatchTrace.ZeroAt (size+1+4) (Round.inSpace surface)
      (meridianPoint (Round.axis (0 : Fin (size+1))) (physical beta label)) := by
  have contains (site : ℝ × ℝ) (inChamber : interior site.1 site.2) :
      FoldedEndpointOrbitTangents.ContainsOrbit (Round.inSpace surface) (Function.uncurry physical site) := by
    intro vector unit rotation
    have normOne := (FoldedGraphTargets.target_norm rotation vector unit (physical site.1 site.2)).trans
      (regular site.1 site.2 inChamber).2.1
    let placed : Sphere (size+1+5) := ⟨_,mem_sphere_zero_iff_norm.mpr normOne⟩
    refine ⟨placed,?_,rfl⟩
    rw [image]
    apply subset_closure
    exact ⟨site.1,inChamber.1,site.2,⟨by linarith [inChamber.2.1,Real.pi_pos],inChamber.2.2.le⟩,vector,unit,rotation,rfl⟩
  intro beta label inside
  obtain ⟨smooth,rank⟩ := immersion (beta,label) inside
  have sample := regular beta label inside
  have near : Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo (0 : ℝ) (Real.pi/6) ∈ 𝓝 (beta,label) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  exact FoldedEndpointPhysicalTrace.zero_at_sample size physical surface contains (site := (beta,label))
    inside smooth rank (by filter_upwards [near] with arg member; exact (regular arg.1 arg.2 member).2.1)
    sample.2.2.2.1 sample.2.2.2.2 (trace beta label inside)

theorem folded_zero_trace_endpoint_geometry : Cartan.Spec.folded_zero_trace_endpoint_geometry := by
  intro moving dim lower
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube
    have hp : 0 < param := by
      have large : (1 : ℝ) < (size+1 : ℕ) := by exact_mod_cast (show 1 < size+1 by omega)
      exact div_pos (by norm_num) (sub_pos.mpr large)
    obtain ⟨cutoff,cutoffPos,fine⟩ := cartan_folded_smoothed_slice_buffer moving (size+1) lower tube
    refine ⟨cutoff,cutoffPos,?_⟩
    intro rows force ready sectionMap map height solution jet
    have regularRows (band) := (ready.1 band).1
    have buffer := fine rows (fun band => ⟨regularRows band,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
    refine ⟨?_,FoldedEndpointSideExchange.solution_symmetry moving rows (by omega) solution⟩
    apply FoldedEndpointPatchCriterion.minimal_of_chamber (by omega) tube regularRows buffer solution
    let physical := physicalAngularGraph param sectionMap height
    have bound (time label : ℝ) (hl : label ∈ labels) : |height time label| ≤ 1/2^18 :=
      (jet.1 time label hl).trans (by norm_num)
    exact endpoint_tests size physical (range map) solution.image
      (FoldedEndpointPrincipalMeridian.regular hp tube regularRows buffer solution.smoothHeight bound)
      (fun site inside => FoldedEndpointPrincipalMeridian.immersed_graph hp tube regularRows buffer
        solution.smoothHeight bound (site := site) inside)
      (fun _ _ inside => FoldedEndpointOrbitClosure.endpoint_trace (by omega) solution inside)

end Cartan.Proof
