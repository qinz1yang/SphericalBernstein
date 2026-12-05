import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- Extend the signed physical trace from the matrix binding disk. For a sufficiently small binding collar its cut-off density error vanishes at zero height and is arbitrarily small in value and intrinsic first derivative. -/
def cartan_folded_binding_cutoff_error : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := 3 / ((dim : ℝ) - 1); Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ tolerance : ℝ, 0 < tolerance → ∃ scale : ℝ, 0 < scale ∧ ∃ core : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim core ∧ Cartan.FoldedCenterPreparation.DensityBounds param tolerance sectionMap (Cartan.FoldedCenterPreparation.bindingError param scale sectionMap core)

end Cartan.Spec
