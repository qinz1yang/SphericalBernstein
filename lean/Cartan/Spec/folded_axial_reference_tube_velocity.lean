import Cartan.Defs
import Cartan.Lib.FoldedPhysicalParallelCoordinates
import Cartan.Lib.BindingCayleyColumns

namespace Cartan.Spec

/-- For one fixed smooth buffered row family, a compact axial clock bound gives a uniform physical time speed for the angular parallel tube chart at the identity rotation. -/
def folded_axial_reference_tube_velocity : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection moving rows) → ∀ clock : ℝ, (∀ time : ℝ, time ≤ 0 → |Cartan.timeRate param time * deriv Cartan.FoldedPhysicalParallelCoordinates.timeAxis time| ≤ clock) → ∃ speed : ℝ, 0 ≤ speed ∧ ∀ time : ℝ, time ≤ 0 → ∀ label angle : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |angle| < 1 / 2 ^ 22 → let coord := Cartan.BindingCayleyColumns.center time label angle; let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ‖Cartan.timeRate param time • Cartan.coordinateDeriv (Cartan.tubeChart points) coord 0‖ ≤ speed

end Cartan.Spec
