import Cartan.Defs
import Cartan.Lib.FoldedLiftChamberChords
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- At positive source matrix radius the undilated round meridian has unit norm and is continuously differentiable in both real parameters, including at the axial face and the chamber walls. -/
def folded_round_section_offbinding_unit_c1 : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → ∀ site ∈ Cartan.FoldedLiftChords.chamber, let sectionMap := Cartan.Folded.roundSection data rows; ‖sectionMap site.1 site.2‖ = 1 ∧ ContDiffAt ℝ 1 (Function.uncurry sectionMap) site

end Cartan.Spec
