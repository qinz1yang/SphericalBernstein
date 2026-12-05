import Cartan.Defs
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- A short smooth height in a signed round tube gives an embedded sphere. Its restriction is signed exactly when its graph is invariant under the group and preserved by reflection. -/
def round_short_graph_embedding_and_signed_symmetry : Prop :=
  ∀ (dim : ℕ) (map : Cartan.SharpContinuation.SphereMap dim) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.Round.Embedding (dim := dim + 4) map → Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal → ∀ width : ℝ, Cartan.Round.TubeCoordinates (Set.range map) normal width → Cartan.Round.AmbientGraph (Set.range map) normal width → ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → (∀ foot ∈ Cartan.Round.inSpace (Set.range map), |offset foot| < width) → let image := Cartan.Round.graph (Set.range map) normal offset; (∃ graphMap : Cartan.SharpContinuation.SphereMap dim, Cartan.Round.Embedding (dim := dim + 4) graphMap ∧ Set.range graphMap = image) ∧ (Cartan.FoldedGateNormalChart.SignedOn dim (Set.range map) offset ↔ Cartan.invariant image ∧ Cartan.sigma '' image = image)

end Cartan.Spec
