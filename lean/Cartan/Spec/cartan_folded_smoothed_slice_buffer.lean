import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- Strict radial descent and a smaller regular, injective parallel slice tube persist for all sufficiently close cap-preserving rows. The squared axial coordinate includes the axial face, and the uniform stretch bounds include both angular walls. -/
def cartan_folded_smoothed_slice_buffer : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := 3 / ((dim : ℝ) - 1); Cartan.Folded.BufferedTube data param → ∃ bound : ℝ, 0 < bound ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → Cartan.FoldedCenterPreparation.SixJetClose (Cartan.Folded.fittedRows data param) rows bound → Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection data rows)

end Cartan.Spec
