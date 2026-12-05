import Cartan.Defs
import Cartan.Lib.AngularSlopeBochner

namespace Cartan.Spec

/-- A continuous lower bound for the punctured drift Laplacian is nonpositive at a regular graph maximum. This covers both a regular drift and a reflected axial face with nonnegative residue. -/
def angular_graph_axial_maximum_test : Prop :=
  ∀ (size : ℕ), 2 ≤ size → ∀ (graph : Cartan.AngularCylinder.LevelGraph size) (drift : ℝ → ℝ) (test lower : Cartan.AngularCylinder.Point size → ℝ) (point : Cartan.AngularCylinder.Point size), Cartan.AngularCylinder.admissibleDrift graph drift → point ∈ graph.carrier → graph.positivePairing point → graph.slope point ≤ 1 / 4 → ContDiffAt ℝ 2 test point → ContinuousWithinAt lower graph.carrier point → IsMaxOn test graph.carrier point → (∀ other ∈ graph.carrier, other.1 ≠ 0 → lower other ≤ graph.driftLaplacian drift test other) → lower point ≤ 0

end Cartan.Spec
