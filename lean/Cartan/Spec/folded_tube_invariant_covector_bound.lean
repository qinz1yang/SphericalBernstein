import Cartan.Defs
import Cartan.Lib.FoldedTubeVolumeJets
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.BindingCayleyColumns

namespace Cartan.Spec

/-- On a buffered regular tube, a uniform bound for the physical time speed controls the inverse-metric length of every rotation-independent scalar jet by its three scaled coordinate components. The factor is uniform up to the walls. -/
def folded_tube_invariant_covector_bound : Prop :=
  ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (param : ℝ), 0 < param → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ speed : ℝ, 0 ≤ speed → ∃ factor : ℝ, 0 ≤ factor ∧ ∀ time label angle : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |angle| < 1 / 2 ^ 22 → let points := Cartan.Folded.sectionSlice sectionMap; let coord := Cartan.BindingCayleyColumns.center time label angle; ‖Cartan.timeRate param time • Cartan.coordinateDeriv (Cartan.tubeChart points) coord 0‖ ≤ speed → ∀ field : ℝ → ℝ → ℝ → ℝ, let jet := Cartan.coordinateDeriv (Cartan.FoldedTubeVolumeJets.chartLift field) coord; Cartan.FoldedTubeVolumeJets.jetLength points param coord jet ≤ factor * (|Cartan.timeRate param time * jet 0| + |jet 1| + |jet 2|)

end Cartan.Spec
