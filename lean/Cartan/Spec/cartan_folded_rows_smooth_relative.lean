import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- Smooth the 96 fitted radial splines on the real line, keeping their values on the two prescribed closed collars and approximating all derivatives through order six on the open unit interval. -/
def cartan_folded_rows_smooth_relative : Prop :=
  ∀ (data : Cartan.MovingData) (param tolerance : ℝ), 0 < tolerance → let original := Cartan.Folded.fittedRows data param; ∃ rows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows ∧ Cartan.FoldedCenterPreparation.SixJetClose original rows tolerance

end Cartan.Spec
