import Cartan.Defs
import Cartan.Lib.FoldedTestMeridian
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- Each physical graph sample has one log radius and one axial entry common to every height field. Its nonaxial part is the corresponding buffered ray evaluated at the field value and the whole sample is unit. -/
def folded_log_radius_presents_angular_graph : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ beta ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ label ∈ Cartan.SharpContinuation.labels, ∃ logq axial : ℝ, ∀ height : Cartan.Field ℝ, let sample := Cartan.Folded.physicalAngularGraph param sectionMap height beta label; sample = Cartan.FoldedTestMeridian.assemble axial (Cartan.FoldedTestMeridian.ray param sectionMap ((logq, label), height logq label)) ∧ ‖sample‖ = 1

end Cartan.Spec
