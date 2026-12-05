import Cartan.Defs
import Cartan.Lib.MovingWindowForms
import Cartan.Lib.CellSchurMoments

namespace Cartan.Spec

/-- Conjugated chamber tests restrict to continuously differentiable cell heights. One linear map reads their shared face means, whose four local coordinates equal the weighted shape moments, including the seam and focal conventions. -/
def cartan_cylinder_shared_trace_moments : Prop :=
  ∀ (param ref upper : ℝ), 0 ≤ param → 0 ≤ ref → ∃ traces : Cartan.Folded.chamberTests →ₗ[ℝ] Cartan.Coords Cartan.Mesh.cylinder.faces, ∀ (test : Cartan.Folded.chamberTests) (cell : Cartan.Cell Cartan.Mesh.cylinder), let height := Cartan.MovingWindowForms.cellHeight param ref upper cell test; ContDiff ℝ 1 (Function.uncurry height) ∧ Cartan.CellSchurMoments.shapeMoments cell height = Cartan.CellSchurMoments.gatherFaces cell (traces test)

end Cartan.Spec
