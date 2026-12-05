import Cartan.Defs
import Cartan.Lib.FoldedSquareParallelJets

namespace Cartan.Spec

/-- On a closed interior source strip, sufficiently small six-jet row errors uniformly control the value and the first two full derivatives of the squared axial and three nonaxial coordinates. -/
def folded_square_source_section_jets : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube data param → ∀ left right : ℝ, 0 < left → left < right → right < 1 → ∀ tolerance : ℝ, 0 < tolerance → ∃ bound : ℝ, 0 < bound ∧ ∀ rows : Cartan.Folded.BandRows, let original := Cartan.Folded.fittedRows data param; Cartan.FoldedCenterPreparation.SmoothCapRows original rows → Cartan.FoldedCenterPreparation.SixJetClose original rows bound → Cartan.FoldedSquareParallelJets.SourceJetsClose (Cartan.Folded.roundSection data original) (Cartan.Folded.roundSection data rows) (Set.Icc left right) tolerance

end Cartan.Spec
