import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- If the angular height vanishes on the central seam, the closed graph range contains the entire fixed axial sphere. -/
def folded_seam_binding_in_graph_range : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 1 < dim → ∀ (rows : Cartan.Folded.BandRows) (height : Cartan.Field ℝ), (∀ logq, height logq 0 = 0) → {point : Cartan.Sphere (dim + 5) | Cartan.sigma point = point} ⊆ Cartan.SharpContinuation.graphRange dim (Cartan.Folded.roundSection moving rows) height

end Cartan.Spec
