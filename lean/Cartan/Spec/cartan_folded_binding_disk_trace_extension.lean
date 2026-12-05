import Cartan.Defs
import Cartan.Lib.FoldedBindingCollar

namespace Cartan.Spec

/-- Extend the physical trace from an open binding cap in the source meridian to a smooth signed ambient force. The cap width works for every regular label and unit axial direction. -/
def cartan_folded_binding_disk_trace_extension : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ) (param : ℝ), 8 ≤ dim → 0 < param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → let sectionMap := Cartan.Folded.roundSection data rows; ∃ core : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim core ∧ Cartan.FoldedBindingCollar.CenterTrace param sectionMap core

end Cartan.Spec
