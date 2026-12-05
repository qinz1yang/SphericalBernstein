import Cartan.Spec.folded_zero_trace_endpoint_geometry
import Cartan.Spec.folded_angular_principal_meridian
import Cartan.Spec.folded_signed_principal_orbit_trace
import Cartan.Spec.folded_angular_principal_orbit_density
import Cartan.Spec.folded_seam_binding_in_graph_range
import Cartan.Spec.folded_signed_orbit_closure_domains
import Cartan.Spec.round_minimal_of_dense_patch_tests
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

namespace Cartan.Glue

theorem folded_zero_trace_endpoint_geometry :
    Cartan.Spec.folded_angular_principal_meridian →
    Cartan.Spec.folded_signed_principal_orbit_trace →
    Cartan.Spec.folded_angular_principal_orbit_density →
    Cartan.Spec.folded_seam_binding_in_graph_range →
    Cartan.Spec.folded_signed_orbit_closure_domains →
    Cartan.Spec.round_minimal_of_dense_patch_tests →
    Cartan.Spec.folded_zero_trace_endpoint_geometry := by
  intro regularMeridian orbitTrace orbitDensity seamBinding orbitDomains denseTests moving dim lower param tube
  obtain ⟨cutoff, positive, bufferAt⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim lower tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap map height solution jet
  let physical := Folded.physicalAngularGraph param sectionMap height
  let samples := FoldedEndpointOrbits.signedSamples dim physical
  have smooth (band) := (ready.1 band).1
  have buffer := bufferAt rows (fun band => ⟨smooth band, (ready.1 band).2.1⟩)
    (fun band => (ready.1 band).2.2)
  have regular := regularMeridian moving dim lower tube rows smooth buffer height solution.smoothHeight
    (fun logq label member => (jet.1 logq label member).trans (by norm_num))
  have image : Set.range map = closure samples := solution.image.trans
    (orbitDensity moving dim lower tube rows smooth buffer height solution.continuousHeight solution.odd)
  have included : samples ⊆ Set.range map := by rw [image]; exact subset_closure
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unitAxis : ‖axis‖ = 1 := by simp [axis, Round.axis]
  have zeroTrace (beta label) (inside : interior beta label) : (physicalGeometry dim physical beta label).trace = 0 := by
    simpa only [sub_self, zero_mul] using solution.trace beta label inside axis unitAxis
  have minimal : Round.Minimal (dim + 4) (Round.inSpace (Set.range map)) := by
    refine denseTests (dim + 4) (Set.range map) (Round.inSpace samples) (Set.image_mono included) ?_
      (orbitTrace dim (by omega) physical _ regular included zeroTrace)
    rw [image]
    exact image_closure_subset_closure_image continuous_subtype_val
  have onSeam (logq : ℝ) : height logq 0 = 0 := by
    have member : (0 : ℝ) ∈ SharpContinuation.labels := by
      constructor <;> linarith [Real.pi_pos]
    have odd := solution.odd logq 0 member
    rw [neg_zero] at odd
    linarith
  refine ⟨minimal, orbitDomains dim (by omega) physical map solution.embedding image ?_⟩
  rw [solution.image]
  exact seamBinding moving dim (by omega) rows height onSeam

end Cartan.Glue
