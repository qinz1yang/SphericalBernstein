import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- Given a smooth unit normal along a spherical surface and smooth normal tube coordinates of radius r, consider a regular patch of the surface with base z. For every height h smooth at z with |h(z)| < r, the graph symbol at z is positive definite for every choice of height gradient. -/
def round_normal_tube_graph_symbol_posdef : Prop :=
  ∀ (n : ℕ) (surface : Set (Cartan.Sphere (n + 1))) (normal : Cartan.Round.Space (n + 2) → Cartan.Round.Space (n + 2)) (radius : ℝ), Cartan.Round.UnitNormal n (Cartan.Round.inSpace surface) normal → Cartan.Round.TubeCoordinates surface normal radius → ∀ point (patch : Cartan.Round.Patch n (n + 2)), patch.At (Cartan.Round.inSpace surface) point → ∀ height : Cartan.Round.Space n → ℝ, ContDiffAt ℝ Cartan.Round.smoothOrder height patch.base → |height patch.base| < radius → (Cartan.Round.graphSymbol patch.chart (normal ∘ patch.chart) height patch.base).PosDef

end Cartan.Spec
