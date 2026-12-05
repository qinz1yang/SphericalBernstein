import Cartan.Defs
import Cartan.Lib.BindingGateMatrixDisk

namespace Cartan.Spec

/-- On one matrix disk common to the gate, parametrize the physical blocks in the binding collar by the radial matrix key. The matrix displacement from the identity is one-half Lipschitz, the scalar is uniformly Lipschitz, and the parametrization describes the entire image in the open collar for every axial direction. -/
def folded_gate_binding_polar_disk_projection : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows) (force : Cartan.Vec (dim + 6) → ℝ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∃ width : ℝ, 0 < width ∧ width < 1 / 4 ∧ ∃ bound : NNReal, ∀ state ∈ Cartan.FoldedGateImages.imageGate dim sectionMap force, ∃ (projection : Cartan.Vec 5 → Cartan.Vec 5) (vertical : Cartan.Vec 5 → ℝ), Cartan.BindingGateMatrixDisk.PolarDisk state.2 width bound projection vertical

end Cartan.Spec
