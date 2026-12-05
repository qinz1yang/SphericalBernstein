import Cartan.Lib.FoldedTubeVolumeJets

noncomputable section

open Set Filter
open scoped Topology

namespace Cartan.FoldedRatioSlopeCongruence

open Folded FoldedTubeVolumeJets FoldedAngularSpliceAssembly

private theorem partials_eq {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {field other : Coords 6 → target} {coord : Coords 6} (germ : field =ᶠ[𝓝 coord] other) :
    coordinateDeriv field coord = coordinateDeriv other coord := by
  funext index
  have line : Tendsto (Function.update coord index) (𝓝 (coord index)) (𝓝 coord) := by
    simpa only [Function.update_eq_self] using (hasDerivAt_update coord index (coord index)).continuousAt.tendsto
  exact (germ.comp_tendsto line).deriv_eq

private theorem chart_eq {points other : Field (Vec 3)} {coord : Coords 6}
    (same : points (coord 0) = other (coord 0)) : tubeChart points coord = tubeChart other coord := by
  have parallelEq : parallelSlice points (coord 0) (coord 1) (coord 2) =
      parallelSlice other (coord 0) (coord 1) (coord 2) := by
    simp only [parallelSlice, sliceNormal, derivAxis, Fin.isValue, one_ne_zero, ite_false, same]
  simp only [tubeChart, parallelEq]

private theorem ratio_eq {param time label angle : ℝ} {sectionMap other : Field (Vec 4)}
    (same : sectionSlice sectionMap time = sectionSlice other time) :
    ratio param sectionMap time label angle = ratio param other time label angle := by
  have tangent : derivAxis 1 (sectionSlice sectionMap) time = derivAxis 1 (sectionSlice other) time := by
    change deriv (sectionSlice sectionMap time) = deriv (sectionSlice other time)
    rw [same]
  simp only [ratio, measureSlice, sliceNormal, derivAxis, Fin.isValue, one_ne_zero, ite_false, tangent, same]

theorem slope_eq {param : ℝ} {sectionMap other : Field (Vec 4)} {coord : Coords 6}
    (germ : sectionSlice sectionMap =ᶠ[𝓝 (coord 0)] sectionSlice other) :
    jetLength (sectionSlice sectionMap) param coord (coordinateDeriv (chartLift (ratio param sectionMap)) coord) =
      jetLength (sectionSlice other) param coord (coordinateDeriv (chartLift (ratio param other)) coord) := by
  have sites : ∀ᶠ site : Coords 6 in 𝓝 coord, sectionSlice sectionMap (site 0) = sectionSlice other (site 0) :=
    (continuous_apply (0 : Fin 6)).continuousAt.tendsto germ
  have vel := partials_eq (sites.mono fun _ eqn => chart_eq eqn)
  have grad : coordinateDeriv (chartLift (ratio param sectionMap)) coord =
      coordinateDeriv (chartLift (ratio param other)) coord :=
    partials_eq (sites.mono fun _ eqn => ratio_eq eqn)
  simp only [jetLength, tubeMetric, vel, grad]

end Cartan.FoldedRatioSlopeCongruence
