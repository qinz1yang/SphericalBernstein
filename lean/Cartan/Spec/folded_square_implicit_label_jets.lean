import Cartan.Defs
import Cartan.Lib.FoldedSquareParallelJets

namespace Cartan.Spec

/-- A bracketed transverse reference level gives a jointly twice continuously differentiable normalized slice. Uniform source two-jet closeness on the bracket transfers to two label derivatives at the candidate's own inverse radius. -/
def folded_square_implicit_label_jets : Prop :=
  ∀ (reference : Cartan.Field (Cartan.Vec 4)) (low high left right : ℝ), 0 < low → low < high → high < 1 → 0 < left → left < right → right < 1 → Cartan.FoldedSquareParallelJets.RegularSource reference (Set.Icc left right) → Cartan.FoldedSquareParallelJets.InteriorRoots reference (Set.Icc low high) left right → let fitted := Cartan.FoldedCenterPreparation.sliceAtSquare reference; (∀ square ∈ Set.Icc low high, ∀ label ∈ Cartan.FoldedSquareTube.labels, ContDiffAt ℝ 2 (Function.uncurry fitted) (square, label)) ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ delta : ℝ, 0 < delta ∧ ∀ actual : Cartan.Field (Cartan.Vec 4), Cartan.FoldedSquareParallelJets.InteriorRoots actual (Set.Icc low high) left right → Cartan.FoldedSquareParallelJets.SourceJetsClose reference actual (Set.Icc left right) delta → Cartan.FoldedSquareParallelJets.LabelJetsClose fitted (Cartan.FoldedCenterPreparation.sliceAtSquare actual) (Set.Icc low high) tolerance

end Cartan.Spec
