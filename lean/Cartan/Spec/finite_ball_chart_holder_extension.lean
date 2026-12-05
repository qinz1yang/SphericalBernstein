import Cartan.Defs
import Cartan.Lib.PhysicalSlopeCharts

namespace Cartan.Spec

/-- Uniform first derivative Hölder bounds for a trace on finitely many unit coordinate balls of a compact set give an ambient representative with the same exponent and a uniform global bound. -/
def finite_ball_chart_holder_extension : Prop :=
  ∀ (dim amb count : ℕ) (carrier : Set (Cartan.Vec amb)) (charts : Fin count → Cartan.PhysicalSlopeCharts.BallChart dim amb carrier), IsCompact carrier → (∀ point ∈ carrier, ∃ index, point ∈ (charts index).param '' Metric.ball 0 1) → ∀ exponent constant : ℝ, 0 < exponent → exponent ≤ 1 → 0 ≤ constant → ∃ bound : ℝ, 0 ≤ bound ∧ ∀ height : Cartan.Vec amb → ℝ, (∀ index, Cartan.EllipticRegularity.HolderJetBound (Metric.ball 0 1) 1 exponent constant (height ∘ (charts index).param)) → ∃ representative : Cartan.Vec amb → ℝ, Set.EqOn representative height carrier ∧ Cartan.EllipticRegularity.HolderJetBound Set.univ 1 exponent bound representative

end Cartan.Spec
