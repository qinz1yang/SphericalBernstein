import Cartan.Spec.folded_sharp_prescribed_trace_bounds
import Cartan.Spec.folded_prescribed_fitted_tube_jet_margin
import Cartan.Spec.folded_prescribed_frozen_tube_jet_stability
import Cartan.Spec.folded_prescribed_volume_tube_jet_correction
import Cartan.Spec.folded_prescribed_unit_tube_readout
import Cartan.Spec.folded_prescribed_regular_oriented_trace
import Cartan.Spec.folded_prescribed_signed_trace_extension
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

namespace Cartan.Glue

open Folded FoldedCenterPreparation FoldedPrescribedCylinderPullback SharpContinuation

theorem folded_sharp_prescribed_trace_bounds :
    Cartan.Spec.folded_prescribed_fitted_tube_jet_margin →
    Cartan.Spec.folded_prescribed_frozen_tube_jet_stability →
    Cartan.Spec.folded_prescribed_volume_tube_jet_correction →
    Cartan.Spec.folded_prescribed_unit_tube_readout →
    Cartan.Spec.folded_prescribed_regular_oriented_trace →
    Cartan.Spec.folded_prescribed_signed_trace_extension →
    Cartan.Spec.folded_sharp_prescribed_trace_bounds := by
  intro fitted stable correct readout orient extend moving dim large param forces tube cylinder
  obtain ⟨loss, positive, fittedJet⟩ := fitted moving dim large forces tube cylinder
  have frozen := stable moving dim large tube cylinder loss positive _ _ fittedJet
  have correction := correct moving dim large tube cylinder loss positive
  have geometry : FineCenters moving dim (fun rows force =>
      SmoothCapRows (fittedRows moving param) rows ∧ SectionBuffer (roundSection moving rows) ∧
        SignedForce dim force) := by
    obtain ⟨cut, cutPos, atRows⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim large tube
    refine ⟨cut, cutPos, ?_⟩
    intro rows force ready
    have caps : SmoothCapRows (fittedRows moving param) rows :=
      fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
    refine ⟨caps, atRows rows caps (fun band => (ready.1 band).2.2), ?_⟩
    obtain ⟨_, _, _, _, smooth, rotations, reflection, _⟩ := ready
    exact ⟨smooth, rotations, reflection⟩
  obtain ⟨cut, cutPos, atRows⟩ := (frozen.and correction).and geometry
  refine ⟨cut, cutPos, ?_⟩
  intro rows force ready sectionMap _ time inTime map height solution gate graph model
  obtain ⟨⟨frozenJet, correctJet⟩, caps, buffer, signed⟩ := atRows rows force ready
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have axisUnit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  have actual := correctJet _ _ frozenJet axis axisUnit
  simp only [sub_add_cancel] at actual
  obtain ⟨orientation, unitSign, regularEq⟩ :=
    orient moving dim large tube rows caps buffer force time map height solution gate graph model axis axisUnit
  let scale := orientation * (1 - time)
  have scaleBound : |scale| ≤ 1 := by
    rw [show scale = orientation * (1 - time) by rfl, abs_mul, unitSign, one_mul,
      abs_of_nonneg (sub_nonneg.mpr inTime.2)]
    linarith [inTime.1]
  obtain ⟨smooth, bounds⟩ := readout moving dim large tube rows caps buffer force signed axis axisUnit
    _ _ actual scale scaleBound height graph model
  exact ⟨ambientForce axis force scale, smooth, bounds,
    extend moving dim large tube rows caps buffer force signed axis axisUnit scale height
      solution.continuousHeight solution.odd gate.1 graph model regularEq⟩

end Cartan.Glue
