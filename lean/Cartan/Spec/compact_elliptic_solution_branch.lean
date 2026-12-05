import Cartan.Defs
import Cartan.Lib.EllipticContinuationCharts

namespace Cartan.Spec

/-- A compact closed gate with uniform strict improvement and a seed at time zero admits a continuous solution branch from that seed through time one. Local Banach equations have an injective compact-perturbation energy linearization and weak-to-strong elliptic estimates. -/
def compact_elliptic_solution_branch : Prop :=
  ∀ (state strong target energy : Type) [MetricSpace state] [NormedAddCommGroup strong] [NormedSpace ℝ strong] [CompleteSpace strong] [NormedAddCommGroup target] [NormedSpace ℝ target] [CompleteSpace target] [NormedAddCommGroup energy] [InnerProductSpace ℝ energy] [CompleteSpace energy] (solutions : Set (ℝ × state)) (gauge : ℝ × state → ℝ) (seed : state) (margin : ℝ), Continuous gauge → 0 < margin → (0, seed) ∈ Cartan.EllipticContinuation.closedGate solutions gauge → IsCompact (Cartan.EllipticContinuation.closedGate solutions gauge) → (∀ point ∈ Cartan.EllipticContinuation.closedGate solutions gauge, gauge point ≤ -margin ∧ Cartan.EllipticContinuation.regularChart strong target energy solutions point) → ∃ branch : Set.Icc (0 : ℝ) 1 → state, Continuous branch ∧ branch ⟨0, le_rfl, zero_le_one⟩ = seed ∧ ∀ time : Set.Icc (0 : ℝ) 1, ((time : ℝ), branch time) ∈ solutions ∧ gauge ((time : ℝ), branch time) ≤ -margin

end Cartan.Spec
