import Cartan.Defs
import Cartan.Lib.FoldedTubeVolumeJets
import Cartan.Lib.FoldedPhysicalParallelCoordinates
import Cartan.Lib.BindingCayleyColumns

namespace Cartan.Spec

/-- For one fixed smooth buffered row family, a compact axial clock bound gives a uniform sum bound for the physical time, label and height partial derivatives of the Jacobian on the left end. -/
def folded_axial_reference_ratio_partials : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection moving rows) → ∀ clock : ℝ, (∀ time : ℝ, time ≤ 0 → |Cartan.timeRate param time * deriv Cartan.FoldedPhysicalParallelCoordinates.timeAxis time| ≤ clock) → ∃ bound : ℝ, 0 ≤ bound ∧ ∀ time : ℝ, time ≤ 0 → ∀ label angle : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |angle| < 1 / 2 ^ 22 → let coord := Cartan.BindingCayleyColumns.center time label angle; let jet := Cartan.coordinateDeriv (Cartan.FoldedTubeVolumeJets.chartLift (Cartan.FoldedAngularSpliceAssembly.ratio param (Cartan.Folded.roundSection moving rows))) coord; |Cartan.timeRate param time * jet 0| + |jet 1| + |jet 2| ≤ bound

end Cartan.Spec
