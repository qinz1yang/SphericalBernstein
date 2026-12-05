import Cartan.Spec.folded_gate_off_binding_sheet_bounds
import Cartan.Spec.folded_gate_uniform_radius_label_lipschitz
import Cartan.Spec.folded_gate_off_binding_graph_boxes
import Cartan.Spec.folded_gate_meridian_coorientation
import Cartan.Spec.round_box_prescribed_graph_control
import Cartan.Spec.divergence_first_jet_interior_estimates
import Cartan.Spec.round_box_sheet_composition_bounds

namespace Cartan.Glue

open Metric Filter Folded FoldedCenterPreparation SharpContinuation DivergenceJets

theorem folded_gate_off_binding_sheet_bounds :
    Cartan.Spec.folded_gate_uniform_radius_label_lipschitz →
    Cartan.Spec.folded_gate_off_binding_graph_boxes →
    Cartan.Spec.folded_gate_meridian_coorientation →
    Cartan.Spec.round_box_prescribed_graph_control →
    Cartan.Spec.divergence_first_jet_interior_estimates →
    Cartan.Spec.round_box_sheet_composition_bounds →
    Cartan.Spec.folded_gate_off_binding_sheet_bounds := by
  intro modulus boxes coorientation control interiorEstimate compose
  intro moving dim rows force tolerance dimension param sectionMap tube _cylinder prepared buffer
  intro states limit inGate converges point member outside
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(prepared.1 band).1, (prepared.1 band).2.1⟩
  have signedForce : SignedForce dim force :=
    ⟨prepared.2.2.2.2.1, prepared.2.2.2.2.2.1, prepared.2.2.2.2.2.2.1⟩
  obtain ⟨box, window, heights, slopeBound, contains, graphs⟩ :=
    boxes moving dim dimension tube rows caps buffer force
      (modulus moving dim dimension tube rows caps buffer force) states limit inGate converges point member outside
  obtain ⟨firstBound, width, lower, upper, bounds, nonneg, widthPos, lowerPos, ordered, equations⟩ :=
    control dim box force signedForce.1 slopeBound
  have atIndex (index : ℕ) : ∃ flux source, ControlledEquation (ball 0 3) firstBound width lower upper
      bounds flux source (heights index) := by
    obtain ⟨map, angle, solution, jet, image⟩ := inGate index
    obtain ⟨normal, signed, _, prescribed⟩ := coorientation moving dim dimension tube rows caps buffer
      force signedForce (states index).1 map angle solution jet
    rw [image] at signed prescribed
    exact equations (states index) (heights index) normal (graphs index).1 signed.unit prescribed
  have scalarBounds (order : ℕ) : ∃ bound : ℝ, ∀ index, ∀ base ∈ ball 0 2,
      ‖iteratedFDeriv ℝ order (heights index) base‖ ≤ bound := by
    obtain ⟨bound, _, estimate⟩ := interiorEstimate (dim + 4) (by omega) 0 2 3 firstBound width lower upper
      bounds (by norm_num) (by norm_num) nonneg widthPos lowerPos ordered order
    refine ⟨bound, fun index => ?_⟩
    obtain ⟨flux, source, equation⟩ := atIndex index
    exact (estimate flux source (heights index) equation).2
  refine ⟨window, fun index => box.sheet (heights index), contains,
    Eventually.of_forall (fun index => (graphs index).2), ?_⟩
  intro order
  obtain ⟨bound, boundAt⟩ := compose dim box heights
    (fun index => ⟨(graphs index).1.smooth, (graphs index).1.value⟩) scalarBounds order
  exact ⟨bound, Eventually.of_forall boundAt⟩

end Cartan.Glue
