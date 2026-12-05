import Cartan.Lib.FoldedTubeVolumeJets
import Cartan.Lib.FoldedContactEulerGerms

noncomputable section

open Set Function Filter
open scoped Topology

namespace Cartan.FoldedVolumeRatioGermTransfer

open Folded FoldedTubeVolumeJets FoldedAngularSpliceAssembly FoldedHessianMeridianJet FoldedContactEulerGerms

theorem derivative_congr {size : ℕ} {Value : Type*} [NormedAddCommGroup Value] [NormedSpace ℝ Value]
    {first second : Coords size → Value} {coord : Coords size} (agree : first =ᶠ[𝓝 coord] second) :
    coordinateDeriv first coord = coordinateDeriv second coord := by
  funext index
  have tend : Tendsto (update coord index) (𝓝 (coord index)) (𝓝 coord) := by
    simpa only [update_eq_self] using (hasDerivAt_update coord index (coord index)).continuousAt.tendsto
  exact (agree.comp_tendsto tend).deriv_eq

theorem length_eq {first second : Field (Vec 4)} (param : ℝ) (coord : Coords 6)
    (agree : uncurry (sectionSlice first) =ᶠ[𝓝 (coord 0, coord 1)] uncurry (sectionSlice second)) :
    jetLength (sectionSlice first) param coord (coordinateDeriv (chartLift (ratio param first)) coord) =
      jetLength (sectionSlice second) param coord (coordinateDeriv (chartLift (ratio param second)) coord) := by
  let pos := fun arg : Coords 6 => (arg 0,arg 1)
  have tend : Tendsto pos (𝓝 coord) (𝓝 (coord 0,coord 1)) :=
    ((continuous_apply 0).prodMk (continuous_apply 1)).continuousAt
  have normal := normal_germ agree
  have tangent := axis_germ agree 1
  have acc := axis_germ tangent 1
  have tubeEq : tubeChart (sectionSlice first) =ᶠ[𝓝 coord] tubeChart (sectionSlice second) := by
    filter_upwards [agree.comp_tendsto tend, normal.comp_tendsto tend] with arg eq ne
    change sectionSlice first (arg 0) (arg 1) = sectionSlice second (arg 0) (arg 1) at eq
    change sliceNormal (sectionSlice first) (arg 0) (arg 1) = sliceNormal (sectionSlice second) (arg 0) (arg 1) at ne
    simp only [tubeChart, parallelSlice, eq, ne]
  have jacEq : chartLift (ratio param first) =ᶠ[𝓝 coord] chartLift (ratio param second) := by
    filter_upwards [agree.comp_tendsto tend, normal.comp_tendsto tend, tangent.comp_tendsto tend,
      acc.comp_tendsto tend] with arg eq ne te ae
    simp only [comp_def, uncurry, pos] at eq ne te ae
    simp only [chartLift, ratio, measureSlice, eq, ne, te, ae]
  have metricEq : tubeMetric (sectionSlice first) param coord = tubeMetric (sectionSlice second) param coord := by
    unfold tubeMetric
    rw [derivative_congr tubeEq]
  simp only [jetLength, metricEq, derivative_congr jacEq]

end Cartan.FoldedVolumeRatioGermTransfer
