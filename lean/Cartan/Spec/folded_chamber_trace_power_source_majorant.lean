import Cartan.Defs
import Cartan.Lib.FoldedCenterTraceMass

namespace Cartan.Spec

/-- On sufficiently fine prepared rows the cylinder trace power is bounded by its polynomial majorant in the compact source coordinates, with coefficient eight and half-chamber normalization three. -/
def folded_chamber_trace_power_source_majorant : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterTraceMass.chamberPower dim sectionMap ≤ Cartan.FoldedCenterTraceMass.sourcePower dim sectionMap)

end Cartan.Spec
