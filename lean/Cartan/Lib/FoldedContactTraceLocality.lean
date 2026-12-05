import Cartan.Lib.FoldedHessianMeridianJet

noncomputable section

namespace Cartan.FoldedContactTraceLocality

open Function Filter Topology FoldedHessianMeridianJet

theorem normal_germ {left right : Field (Vec 3)} {site : Site}
    (same : uncurry left =ᶠ[𝓝 site] uncurry right) :
    uncurry (sliceNormal left) =ᶠ[𝓝 site] uncurry (sliceNormal right) := by
  filter_upwards [same, axis_germ same 1] with point position tangent
  exact congrArg direction (congrArg₂ crossVec position tangent)

theorem density_germ {left right : Field (Vec 3)} {site : Site} (param : ℝ)
    (same : uncurry left =ᶠ[𝓝 site] uncurry right) :
    ∀ᶠ point in 𝓝 site, contactDensity left param point.1 point.2 =
      contactDensity right param point.1 point.2 := by
  have frames := same.and (normal_germ same)
  filter_upwards [eventually_eventually_nhds.mpr frames] with point neighborhood
  have parallelEq (angle : ℝ) : uncurry (fun time label => parallelSlice left time label angle)
      =ᶠ[𝓝 point] uncurry (fun time label => parallelSlice right time label angle) := by
    filter_upwards [neighborhood] with arg pair
    exact congrArg₂ (· + ·) (congrArg (Real.cos angle • ·) pair.1) (congrArg (Real.sin angle • ·) pair.2)
  have vertical : parallelSlice left point.1 point.2 = parallelSlice right point.1 point.2 :=
    funext fun angle => (parallelEq angle).self_of_nhds
  funext angle radial angular
  have timeEq := (axis_germ (parallelEq angle) 0).self_of_nhds
  have labelEq := (axis_germ (parallelEq angle) 1).self_of_nhds
  dsimp only [uncurry] at timeEq labelEq
  simp only [contactDensity, timeEq, labelEq, vertical]

theorem trace_germ {left right : Field (Vec 3)} {site : Site} (param : ℝ) (height : Field ℝ)
    (same : uncurry left =ᶠ[𝓝 site] uncurry right) :
    uncurry (contactTrace left param height) =ᶠ[𝓝 site] uncurry (contactTrace right param height) := by
  let first (points : Field (Vec 3)) : Field ℝ := fun time label => deriv (fun slope =>
    contactDensity points param time label (height time label) slope (derivAxis 1 height time label))
      (derivAxis 0 height time label)
  let second (points : Field (Vec 3)) : Field ℝ := fun time label => deriv
    (contactDensity points param time label (height time label) (derivAxis 0 height time label))
      (derivAxis 1 height time label)
  have densities := density_germ param same
  have timeMom : uncurry (first left) =ᶠ[𝓝 site] uncurry (first right) := by
    filter_upwards [densities] with point eqn
    simp only [uncurry, first, eqn]
  have labelMom : uncurry (second left) =ᶠ[𝓝 site] uncurry (second right) := by
    filter_upwards [densities] with point eqn
    simp only [uncurry, second, eqn]
  filter_upwards [same, axis_germ same 1, densities, axis_germ timeMom 0, axis_germ labelMom 1]
    with point position tangent lagEq timeEq labelEq
  dsimp only [uncurry] at *
  dsimp only [first] at timeEq
  dsimp only [second] at labelEq
  simp only [contactTrace, timeEq, labelEq, lagEq, measureSlice, position, tangent]

end Cartan.FoldedContactTraceLocality
