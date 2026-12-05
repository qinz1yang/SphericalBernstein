import Cartan.Defs
import Cartan.Lib.FoldedSquareParallelJets

namespace Cartan.Spec

/-- On a compact family of immersed unit reference curves, two-jet closeness of the centers controls the parallel value and the operator norm of its error differential in label and height. The actual parallel has a full label derivative even at the walls. -/
def folded_square_parallel_jet_transfer : Prop :=
  ∀ (reference : Cartan.Field (Cartan.Vec 3)) (low high : ℝ), (∀ square ∈ Set.Icc low high, ∀ label ∈ Cartan.FoldedSquareTube.labels, ContDiffAt ℝ 2 (Function.uncurry reference) (square, label)) → (∀ square ∈ Set.Icc low high, ∀ label ∈ Cartan.FoldedSquareTube.labels, ‖reference square label‖ = 1 ∧ deriv (reference square) label ≠ 0) → ∀ tolerance : ℝ, 0 < tolerance → ∃ delta : ℝ, 0 < delta ∧ ∀ points : Cartan.Field (Cartan.Vec 3), Cartan.FoldedSquareParallelJets.LabelJetsClose reference points (Set.Icc low high) delta → ∀ square ∈ Set.Icc low high, ∀ pair ∈ Cartan.FoldedSquareTube.rectangle, Cartan.FoldedSquareParallelJets.StripJetAt reference points square pair tolerance

end Cartan.Spec
