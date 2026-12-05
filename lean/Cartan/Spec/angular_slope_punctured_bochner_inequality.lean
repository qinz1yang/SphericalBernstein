import Cartan.Defs
import Cartan.Lib.AngularSlopeBochner

namespace Cartan.Spec

/-- The drifted Bochner and Gauss identities bound the weighted Laplacian of the energy from below off time zero. The energy is twice continuously differentiable and this explicit lower bound is continuous at every positively paired carrier point. -/
def angular_slope_punctured_bochner_inequality : Prop :=
  ∀ (size : ℕ), 2 ≤ size → ∀ (graph : Cartan.AngularCylinder.LevelGraph size) (drift : ℝ → ℝ) (centerTrace quotient prescribed : Cartan.AngularCylinder.Point size → ℝ) (scale : ℝ), (∀ time ≠ 0, ContDiffAt ℝ 1 drift time ∧ deriv drift time ≤ 0) → (ContDiffOn ℝ 1 centerTrace graph.tube ∧ ContDiffOn ℝ 1 quotient graph.tube ∧ ContDiffOn ℝ 1 prescribed graph.tube) → (∀ point ∈ graph.tube, ‖point.2‖ = 1 → point.1 ≠ 0 → Cartan.AngularCylinder.parallelTrace drift graph.distance point = centerTrace point + graph.distance point * quotient point) → (∀ point ∈ graph.carrier, point.1 ≠ 0 → Cartan.AngularCylinder.weightedMean drift graph.defining point = prescribed point) → ∀ point ∈ graph.carrier, graph.positivePairing point → ContDiffAt ℝ 2 (graph.slopeEnergy scale) point ∧ ContinuousAt (graph.slopeBochnerLower centerTrace quotient prescribed scale) point ∧ (point.1 ≠ 0 → graph.slopeBochnerLower centerTrace quotient prescribed scale point ≤ graph.driftLaplacian drift (graph.slopeEnergy scale) point)

end Cartan.Spec
