import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- Suppose each field and its gradient belong to L² on the outer ball, the two sequences converge there in L², and the second jets have a uniform one-eighth Hölder bound on the half ball. The limiting pair has an order-two representative on the quarter ball with the same exponent. -/
def weak_trace_ball_compact_jet_limit : Prop :=
  ∀ (dim : ℕ) (center : Cartan.Vec dim) (radius constant : ℝ) (fields : ℕ → Cartan.Vec dim → ℝ) (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim), 0 < radius → (∀ index, Cartan.EllipticRegularity.HolderJetBound (Metric.ball center (radius / 2)) 2 (1 / 8) constant (fields index)) → Cartan.WeakTraceBallApproximation.PairLimit (Metric.ball center radius) fields (fun index => gradient (fields index)) value derivative → ∃ (field : Cartan.Vec dim → ℝ) (bound : ℝ), Cartan.EllipticRegularity.HolderJetBound (Metric.ball center (radius / 4)) 2 (1 / 8) bound field ∧ Cartan.WeakTraceBallApproximation.RepresentsOn (Metric.ball center (radius / 4)) value derivative field

end Cartan.Spec
