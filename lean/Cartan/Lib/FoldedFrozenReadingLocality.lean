import Cartan.Lib.FoldedFrozenJetWindow
import Cartan.Lib.FoldedContactTraceLocality

namespace Cartan.FoldedFrozenReadingLocality

open Function Filter Topology Folded FoldedHessianMeridianJet FoldedContactTraceLocality
open FoldedAngularSpliceAssembly FoldedContactNormalVariation FoldedSlabPrescribedForce
open FoldedFrozenJetWindow SharpContinuation

private theorem coordinateDeriv_eq {size : ℕ} {Space : Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] {left right : Coords size → Space}
    {coord : Coords size} (same : left =ᶠ[𝓝 coord] right) :
    coordinateDeriv left coord = coordinateDeriv right coord := by
  funext axis
  have continuous : Continuous (fun value : ℝ => update coord axis value) :=
    continuous_const.update axis continuous_id
  have along : Tendsto (update coord axis) (𝓝 (coord axis)) (𝓝 coord) := by
    simpa only [update_eq_self] using (continuous.continuousAt (x := coord axis)).tendsto
  exact (same.comp_tendsto along).deriv_eq

private theorem ratio_eq {first second : Field (Vec 4)} (param : ℝ) {site : ℝ × ℝ}
    (same : uncurry (sectionSlice first) =ᶠ[𝓝 site] uncurry (sectionSlice second)) (angle : ℝ) :
    ratio param first site.1 site.2 angle = ratio param second site.1 site.2 angle := by
  have tangent := axis_germ same 1
  have pos := same.self_of_nhds
  have normal := (normal_germ same).self_of_nhds
  have vel := tangent.self_of_nhds
  have acc := (axis_germ tangent 1).self_of_nhds
  dsimp only [uncurry] at pos normal vel acc
  simp only [ratio, measureSlice, pos, normal, vel, acc]

private theorem metric_eq {left right : Field (Vec 3)} (param : ℝ) (coord : Coords 6)
    (same : uncurry left =ᶠ[𝓝 (coord 0, coord 1)] uncurry right) :
    tubeMetric left param coord = tubeMetric right param coord := by
  have base : Tendsto (fun pos : Coords 6 => (pos 0, pos 1)) (𝓝 coord) (𝓝 (coord 0, coord 1)) :=
    ((continuous_apply (0 : Fin 6)).prodMk (continuous_apply (1 : Fin 6))).continuousAt
  have chart : tubeChart left =ᶠ[𝓝 coord] tubeChart right := by
    filter_upwards [same.comp_tendsto base, (normal_germ same).comp_tendsto base] with pos point normal
    change left (pos 0) (pos 1) = right (pos 0) (pos 1) at point
    change sliceNormal left (pos 0) (pos 1) = sliceNormal right (pos 0) (pos 1) at normal
    simp only [tubeChart, parallelSlice, point, normal]
  simp only [tubeMetric, coordinateDeriv_eq chart]

theorem readings_eq {dim : ℕ} {first second : Field (Vec 4)} {site : Coords 3}
    (same : uncurry (sectionSlice first) =ᶠ[𝓝 (site 0, site 1)] uncurry (sectionSlice second))
    (weighted : ∀ᶠ loc : ℝ × ℝ in 𝓝 (site 0, site 1),
      parallelWeight (parameter dim) first loc.1 loc.2 0 * graphTrace dim first 0 loc.1 loc.2 =
      parallelWeight (parameter dim) second loc.1 loc.2 0 * graphTrace dim second 0 loc.1 loc.2) :
    readings dim first site = readings dim second site := by
  let coord := BindingMeridianBlockAlgebra.extend site
  have base : Tendsto (fun pos : Coords 6 => (pos 0, pos 1)) (𝓝 coord) (𝓝 (site 0, site 1)) :=
    ((continuous_apply (0 : Fin 6)).prodMk (continuous_apply (1 : Fin 6))).continuousAt (x := coord)
  have ratios : ∀ᶠ loc : ℝ × ℝ in 𝓝 (site 0, site 1), ∀ angle : ℝ,
      ratio (parameter dim) first loc.1 loc.2 angle = ratio (parameter dim) second loc.1 loc.2 angle := by
    filter_upwards [eventually_eventually_nhds.mpr same] with loc near angle
    exact ratio_eq (parameter dim) near angle
  have frozen : (fun pos : Coords 6 => frozenForce dim first (pos 0) (pos 1) (pos 2)) =ᶠ[𝓝 coord]
      fun pos => frozenForce dim second (pos 0) (pos 1) (pos 2) := by
    filter_upwards [base weighted, base ratios] with pos numeratorEq ratioEq
    exact congrArg₂ (· / ·) numeratorEq (ratioEq (pos 2))
  have value : frozenForce dim first (site 0) (site 1) (site 2) =
      frozenForce dim second (site 0) (site 1) (site 2) := frozen.self_of_nhds
  have metric := metric_eq (parameter dim) coord same
  have covector := coordinateDeriv_eq frozen
  dsimp only [coord] at metric covector
  simp only [readings, value, metric, covector]

end Cartan.FoldedFrozenReadingLocality
