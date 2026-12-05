import Cartan.Defs
import Cartan.Lib.FoldedCayleyMatrixScalarChart

namespace Cartan.Spec

/-- A scalar of a section with a continuous joint row-and-sample representative near each closed sample converges uniformly on the regular part of every compact window for fine prepared centers. -/
def folded_six_jet_local_readings_compact_transfer : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ quantity : Cartan.Field (Cartan.Vec 4) → Cartan.Coords 3 → ℝ, (∀ site : Cartan.Coords 3, Cartan.FoldedCayleyMatrixScalarChart.closedSample site → Cartan.FoldedCayleyMatrixScalarChart.LocalReading moving param quantity site) → ∀ window : Set ℝ, IsCompact window → ∀ error : ℝ, 0 < error → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ site : Cartan.Coords 3, site 0 ∈ window → Cartan.FoldedFrozenJetWindow.Regular site → |quantity (Cartan.Folded.roundSection moving rows) site - quantity (Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param)) site| ≤ error)

end Cartan.Spec
