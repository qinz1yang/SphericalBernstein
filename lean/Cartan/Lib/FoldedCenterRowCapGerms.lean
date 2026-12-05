import Cartan.Lib.FoldedFrozenCapSource
import Cartan.Lib.FoldedFrozenTubeSamples
import Cartan.Lib.FoldedSharpCenterForceCoordinates

noncomputable section

open Set Filter Function Topology

namespace Cartan.FoldedCenterRowCapGerms

open Folded FoldedSquareTube FoldedCenterPreparation SquarePerturbedCapLevels FoldedFrozenTubeSamples
open FoldedSharpCenterForceCoordinates FoldedSlabTraceCoordinates FoldedInvariantTubeJetMetric

theorem weighted_at (dim : ℕ) (sectionMap : Field (Vec 4)) (time label : ℝ) :
    let param := SharpContinuation.parameter dim
    weightedCenter dim param sectionMap time label = √(1 + (measureSlice (sectionSlice sectionMap) param time label).speed ^ 2) *
      FoldedBindingSourceLoad.density dim sectionMap (sectionBeta sectionMap time label) label := mul_assoc ..

theorem weighted_eq {data : MovingData} {dim : ℕ} (tube : BufferedTube data (SharpContinuation.parameter dim))
    {rows : BandRows} (actual : RadialDescent (roundSection data rows))
    (caps : SmoothCapRows (fittedRows data (SharpContinuation.parameter dim)) rows)
    {time label : ℝ} (outside : FoldedSlice.targetLevel time ∉ middleLevels data (SharpContinuation.parameter dim)) :
    let param := SharpContinuation.parameter dim
    weightedCenter dim param (roundSection data rows) time label =
      weightedCenter dim param (fitted data param) time label := by
  let param := SharpContinuation.parameter dim
  have slice := cap_slice (site := (time,label)) tube caps actual outside
  have speed := congrFun ((FoldedHessianMeridianJet.entries_germ param slice).eq_of_nhds) 2
  have density := FoldedFrozenCapSource.density_at_feet caps (FoldedRadialRowSection.fitted_descent tube) actual dim time label outside
  dsimp only
  rw [weighted_at,weighted_at]
  exact congrArg₂ (fun speed value : ℝ => √(1 + speed ^ 2) * value) speed density

theorem cap_readings {data : MovingData} {dim : ℕ} (tube : BufferedTube data (SharpContinuation.parameter dim))
    {rows : BandRows} (actual : RadialDescent (roundSection data rows))
    (caps : SmoothCapRows (fittedRows data (SharpContinuation.parameter dim)) rows)
    (pos : Triple) (outside : FoldedSlice.targetLevel (pos 0) ∉ middleLevels data (SharpContinuation.parameter dim)) :
    let param := SharpContinuation.parameter dim
    let sectionMap := roundSection data rows
    let profile := weightedCenter dim param sectionMap
    let model := weightedCenter dim param (fitted data param)
    profile (pos 0) (pos 1) = model (pos 0) (pos 1) ∧ chartSlope param sectionMap profile (pos 0) (pos 1) (pos 2) =
      chartSlope param (fitted data param) model (pos 0) (pos 1) (pos 2) := by
  let param := SharpContinuation.parameter dim
  let first := roundSection data rows
  let second := fitted data param
  have slice := cap_slice (site := (pos 0,pos 1)) tube caps actual outside
  have cont : ContinuousAt (fun coord : Coords 6 => FoldedSlice.targetLevel (coord 0)) (full pos) := by
    unfold FoldedSlice.targetLevel; fun_prop (disch := positivity)
  have same : (fun coord : Coords 6 => weightedCenter dim param first (coord 0) (coord 1)) =ᶠ[𝓝 (full pos)]
      fun coord => weightedCenter dim param second (coord 0) (coord 1) := by
    filter_upwards [cont.eventually_mem ((compact_levels tube).isClosed.isOpen_compl.mem_nhds outside)] with coord hc
    exact weighted_eq tube actual caps hc
  refine ⟨weighted_eq tube actual caps outside,?_⟩
  exact congrArg Real.sqrt (congrArg₂ (fun matrix cov => quadratic matrix⁻¹ cov) (metric_germ slice param) (coord_germ same))

end Cartan.FoldedCenterRowCapGerms
