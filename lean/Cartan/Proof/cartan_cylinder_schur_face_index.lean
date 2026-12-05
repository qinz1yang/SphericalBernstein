import Cartan.Spec.cartan_cylinder_schur_face_index
import Cartan.Lib.CylinderRegularCellForm
import Cartan.Lib.CylinderCenteredCellEnergy
import Cartan.Lib.CylinderCertifiedSchurBlock
import Cartan.Lib.CylinderSchurTraceTransfer

namespace Cartan.Proof

theorem cartan_cylinder_schur_face_index : Cartan.Spec.cartan_cylinder_schur_face_index := by
  rintro moving param ref upper flux hp hr control ⟨bounds, checks, inertia⟩
  let field := cylinderCellForm moving param ref upper (-1/256) flux true
  let blocks := fun cell => (localSchur (bounds cell) cell (field cell)).2
  obtain ⟨traces, momentData⟩ := CylinderSchurTraceTransfer.shared param ref upper hp hr
  apply CylinderSchurTraceTransfer.pullback .cylinder Folded.chamberTests blocks traces _ 2 (by decide) inertia
  intro test
  unfold MovingWindowForms.adjustedValue
  apply Finset.sum_le_sum
  intro cell _
  let height := MovingWindowForms.cellHeight param ref upper cell test
  obtain ⟨valid, pivot⟩ := checks cell
  obtain ⟨smooth, moments⟩ := momentData test cell
  have regular := CylinderRegularCellForm.regular moving param ref upper flux hp hr control cell
  rw [← moments]
  exact (CylinderCertifiedSchurBlock.certified cell (field cell) (bounds cell) height regular valid pivot smooth).trans
    (CylinderCenteredCellEnergy.centered cell (field cell) (bounds cell) height regular valid smooth
      (CylinderCertifiedVariance.certified cell (field cell) (bounds cell) height regular valid smooth))

end Cartan.Proof
