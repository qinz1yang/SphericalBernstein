import Cartan.Lib.FoldedInvariantTubeJetMetric
import Cartan.Lib.FoldedPrescribedCylinderPullback
import Cartan.Lib.FoldedPrescribedIncrementBalance
import Cartan.Lib.FoldedSourceDensityCollars
import Cartan.Lib.FoldedCapRowCurvatureControl
import Cartan.Lib.FoldedBindingBarrierCapTransfer

noncomputable section

open Set Filter Function Topology

namespace Cartan.FoldedFrozenTubeSamples

open Folded FoldedCenterPreparation FoldedSquareTube FoldedInvariantTubeJetMetric
open SharpContinuation (parameter)
open FoldedHessianMeridianJet (axis_germ)
open SquarePerturbedCapLevels (middleLevels)

abbrev fitted (data : MovingData) (param : ℝ) := roundSection data (fittedRows data param)
abbrev rayAt (sectionMap : Field (Vec 4)) (pos : Triple) := parallelSlice (sectionSlice sectionMap) (pos 0) (pos 1) (pos 2)
abbrev valueAt (dim : ℕ) (sectionMap : Field (Vec 4)) (pos : Triple) := FoldedSlabPrescribedForce.frozenForce dim sectionMap (pos 0) (pos 1) (pos 2)
def gradientAt (dim : ℕ) (sectionMap : Field (Vec 4)) (pos : Triple) :=
  √(quadratic (tubeMetric (sectionSlice sectionMap) (parameter dim) (full pos))⁻¹
    (coordinateDeriv (valueAt dim sectionMap ∘ read) (full pos)))

abbrev regular (pos : Triple) := pos 1 ∈ Ioo (0:ℝ) (Real.pi/6)
abbrev narrow (pos : Triple) := |pos 2| < 1/2^22

set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
attribute [local irreducible] Folded.roundSection Folded.fittedRows FoldedSlabPrescribedForce.frozenForce

theorem chart_iff (dim : ℕ) (sectionMap : Field (Vec 4)) (valueBound gradientBound : ℝ) :
    FoldedPrescribedCylinderPullback.ChartJetBounds (parameter dim) sectionMap
      (FoldedSlabPrescribedForce.frozenForce dim sectionMap) valueBound gradientBound ↔
    ∀ pos : Triple, regular pos → narrow pos → |valueAt dim sectionMap pos| ≤ valueBound ∧
      gradientAt dim sectionMap pos ≤ gradientBound :=
  ⟨fun bounds pos => bounds (pos 0) (pos 1) (pos 2),fun bounds time label angle => bounds ![time,label,angle]⟩

theorem cap_foot {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (descent : RadialDescent (roundSection data rows))
    (time label : ℝ) (valid : label ∈ labels) (outside : FoldedSlice.targetLevel time ∉ middleLevels data param) :
    sectionBeta (roundSection data rows) time label = sectionBeta (fitted data param) time label ∧
      FoldedRadialRowCollars.InCap (Real.sin (sectionBeta (fitted data param) time label) ^ 2) := by
  let square := FoldedSlice.targetLevel time
  let radial := SquareRadialSelector.root (fitted data param) square label
  have desc := FoldedRadialRowSection.fitted_descent tube
  have inside := Ioo_subset_Icc_self (FoldedSlice.targetLevel_mem time)
  obtain ⟨hr,eqn⟩ := SquareRadialSelector.root_spec desc inside label
  change radial ∈ Icc (0:ℝ) 1 at hr
  change SquareRadialSelector.level (fitted data param) radial label = square at eqn
  have cap : FoldedRadialRowCollars.InCap radial := by
    by_contra hn
    exact outside ⟨(radial,label),FoldedRadialRowCollars.middle_of_not_cap hr valid hn,eqn⟩
  have same : roundSection data rows (SquareRadialSelector.beta radial) label = fitted data param (SquareRadialSelector.beta radial) label := by
    apply SquareRoundSpatialModel.round_congr
    intro band
    rw [SquareRadialSelector.sin_beta_sq hr]
    exact (caps band).2 _ (FoldedRadialRowCollars.native_closed_mem hr) (cap.imp LT.lt.le LT.lt.le)
  have rootEq := SquareRadialSelector.eq_root descent inside hr (show SquareRadialSelector.level (roundSection data rows) radial label = square by
    rw [SquareRadialSelector.level,same]; exact eqn)
  exact ⟨congrArg SquareRadialSelector.beta rootEq.symm, (SquareRadialSelector.sin_beta_sq hr).symm ▸ cap⟩

theorem cap_slice {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (descent : RadialDescent (roundSection data rows))
    {site : ℝ × ℝ} (outside : FoldedSlice.targetLevel site.1 ∉ middleLevels data param) :
    uncurry (sectionSlice (roundSection data rows)) =ᶠ[𝓝 site] uncurry (sectionSlice (fitted data param)) := by
  rw [FoldedFittedCenterHessian.fitted_slice]
  exact FoldedBindingBarrierCapTransfer.cap_germ tube (FoldedRadialRowSection.fitted_descent tube) caps descent outside

theorem curvature_germ {first second : Field (Vec 3)} {site : ℝ × ℝ}
    (eqn : uncurry first =ᶠ[𝓝 site] uncurry second) (param : ℝ) :
    (measureSlice first param site.1 site.2).curv = (measureSlice second param site.1 site.2).curv := by
  have ep : first site.1 site.2 = second site.1 site.2 := eqn.self_of_nhds
  have et : derivAxis 1 first site.1 site.2 = derivAxis 1 second site.1 site.2 := (axis_germ eqn 1).self_of_nhds
  have ea : derivAxis 1 (derivAxis 1 first) site.1 site.2 = derivAxis 1 (derivAxis 1 second) site.1 site.2 := (axis_germ (axis_germ eqn 1) 1).self_of_nhds
  have en : sliceNormal first site.1 site.2 = sliceNormal second site.1 site.2 := (FoldedContactTraceLocality.normal_germ eqn).self_of_nhds
  simp only [measureSlice,ep,et,ea,en]

theorem cap_value {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube data (parameter dim)) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    (pos : Triple) (valid : regular pos) (outside : FoldedSlice.targetLevel (pos 0) ∉ middleLevels data (parameter dim)) :
    valueAt dim (roundSection data rows) pos = valueAt dim (fitted data (parameter dim)) pos := by
  obtain ⟨foot,incap⟩ := cap_foot tube caps buffer.radial _ _ (FoldedBarrierFittedRegularity.chamber_mem (Ioo_subset_Icc_self valid)) outside
  have density := FoldedSourceDensityCollars.cap_density (data := data) caps (site := (sectionBeta (fitted data (parameter dim)) (pos 0) (pos 1),pos 1)) incap dim
  have shapes := curvature_germ (cap_slice tube caps buffer.radial (site := (pos 0,pos 1)) outside) (parameter dim)
  simp only [valueAt,FoldedSlabPrescribedForce.frozenForce,FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube buffer _ _ valid,
    FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube (FoldedCapRowCurvatureControl.fitted_section_buffer tube) _ _ valid,
    foot,density,FoldedAngularSpliceAssembly.ratio,shapes,fitted]

theorem coord_germ {Value : Type*} [NormedAddCommGroup Value] [NormedSpace ℝ Value]
    {first second : Coords 6 → Value} {point : Coords 6} (eqn : first =ᶠ[𝓝 point] second) :
    coordinateDeriv first point = coordinateDeriv second point := by
  funext index
  have path := (hasDerivAt_update point index (point index)).continuousAt.tendsto
  rw [Function.update_eq_self] at path
  exact (eqn.comp_tendsto path).deriv_eq

theorem metric_germ {first second : Field (Vec 3)} {pos : Triple}
    (eqn : uncurry first =ᶠ[𝓝 (pos 0,pos 1)] uncurry second) (param : ℝ) :
    tubeMetric first param (full pos) = tubeMetric second param (full pos) := by
  have project : Tendsto (fun coord : Coords 6 => (coord 0,coord 1)) (𝓝 (full pos)) (𝓝 (pos 0,pos 1)) :=
    (show ContinuousAt (fun coord : Coords 6 => (coord 0,coord 1)) (full pos) by fun_prop).tendsto
  have same : tubeChart first =ᶠ[𝓝 (full pos)] tubeChart second := by
    filter_upwards [project eqn,project (FoldedContactTraceLocality.normal_germ eqn)] with coord ep en
    change first (coord 0) (coord 1) = second (coord 0) (coord 1) at ep
    change sliceNormal first (coord 0) (coord 1) = sliceNormal second (coord 0) (coord 1) at en
    simp only [tubeChart,parallelSlice,ep,en]
  simp only [tubeMetric,coord_germ same]

theorem cap_gradient {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube data (parameter dim)) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    (pos : Triple) (valid : regular pos) (outside : FoldedSlice.targetLevel (pos 0) ∉ middleLevels data (parameter dim)) :
    gradientAt dim (roundSection data rows) pos = gradientAt dim (fitted data (parameter dim)) pos := by
  have timeCont : ContinuousAt (fun coord : Coords 6 => FoldedSlice.targetLevel (coord 0)) (full pos) := by
    unfold FoldedSlice.targetLevel; fun_prop (disch := positivity)
  have labelCont : ContinuousAt (fun coord : Coords 6 => coord 1) (full pos) := (continuous_apply (1 : Fin 6)).continuousAt
  have eqn : valueAt dim (roundSection data rows) ∘ read =ᶠ[𝓝 (full pos)] valueAt dim (fitted data (parameter dim)) ∘ read := by
    filter_upwards [timeCont.eventually_mem ((SquarePerturbedCapLevels.compact_levels tube).isClosed.isOpen_compl.mem_nhds outside),
      labelCont.eventually_mem (Ioo_mem_nhds valid.1 valid.2)] with coord outOfMiddle openLabel
    exact cap_value dimension tube caps buffer (read coord) openLabel outOfMiddle
  unfold gradientAt
  rw [coord_germ eqn,metric_germ (cap_slice tube caps buffer.radial (site := (pos 0,pos 1)) outside)]

end Cartan.FoldedFrozenTubeSamples
