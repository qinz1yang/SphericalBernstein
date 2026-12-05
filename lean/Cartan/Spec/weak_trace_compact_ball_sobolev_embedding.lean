import Cartan.Defs
import Cartan.Lib.OrderedWeakDerivatives

namespace Cartan.Spec

/-- Local L² derivatives through integer order s give a Cᵏ representative on every ball compactly contained in the domain when s exceeds k plus half the dimension. A cutoff gives a globally defined Cᵏ field agreeing there. -/
def weak_trace_compact_ball_sobolev_embedding : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)) (value : Cartan.Vec dim → ℝ) (center : Cartan.Vec dim) (radius : ℝ) (order topOrder : ℕ), IsOpen domain → 0 < radius → Metric.closedBall center radius ⊆ domain → 2 * order + dim < 2 * topOrder → (∀ indices : List (Fin dim), indices.length ≤ topOrder → ∃ field : Cartan.Vec dim → ℝ, Cartan.OrderedWeakDerivatives.HasL2Derivative domain value indices field) → ∃ field : Cartan.Vec dim → ℝ, ContDiff ℝ order field ∧ Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict (Metric.ball center radius))) value field

end Cartan.Spec
