import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- Uniform radial and label partial bounds on one open rectangle give a joint Lipschitz estimate there for the log-radius pullback of a chamber-smooth height. -/
def folded_log_height_box_lipschitz : Prop :=
  ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ upper : ℝ, 0 < upper → ∀ bound : ℝ, 0 ≤ bound → (∀ radius ∈ Set.Ioo (0 : ℝ) upper, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), |Cartan.derivAxis 0 height (Real.log radius) label / radius| ≤ bound ∧ |Cartan.derivAxis 1 height (Real.log radius) label| ≤ bound) → ∃ constant : NNReal, LipschitzOnWith constant (fun site : ℝ × ℝ => height (Real.log site.1) site.2) (Set.prod (Set.Ioo (0 : ℝ) upper) (Set.Ioo (0 : ℝ) (Real.pi / 6)))

end Cartan.Spec
