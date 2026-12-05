import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- Take a regular spherical hypersurface patch of positive dimension, oriented by the restriction of the supplied smooth unit normal along the surface. For every speed u smooth at the patch base, the graph trace at the base for height t times u has derivative at t = 0 equal to the spherical Jacobi operator applied to u there. -/
def round_graph_trace_jacobi_at_zero : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (surface : Set (Cartan.Sphere (n + 1))) (normal : Cartan.Round.Space (n + 2) → Cartan.Round.Space (n + 2)), Cartan.Round.UnitNormal n (Cartan.Round.inSpace surface) normal → ∀ point (patch : Cartan.Round.Patch n (n + 2)), patch.At (Cartan.Round.inSpace surface) point → ∀ speed : Cartan.Round.Space n → ℝ, ContDiffAt ℝ Cartan.Round.smoothOrder speed patch.base → HasDerivAt (fun time : ℝ => Cartan.Round.graphTrace patch.chart (normal ∘ patch.chart) (fun base => time * speed base) patch.base) (Cartan.Round.jacobi patch.chart patch.base (normal point) speed) 0

end Cartan.Spec
