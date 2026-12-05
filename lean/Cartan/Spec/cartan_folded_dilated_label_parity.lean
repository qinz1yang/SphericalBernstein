import Cartan.Defs
import Cartan.Lib.FoldedSmoothCenters

namespace Cartan.Spec

/-- Negating the label of the dilated folded section negates its second matrix coordinate and its height and preserves its other two coordinates, for arbitrary rows. -/
def cartan_folded_dilated_label_parity : Prop :=
  ∀ (data : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param : ℝ), let physical := Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows); ∀ beta label : ℝ, let point := physical beta label; physical beta (-label) = !₂[point 0, -(point 1), point 2, -(point 3)]

end Cartan.Spec
