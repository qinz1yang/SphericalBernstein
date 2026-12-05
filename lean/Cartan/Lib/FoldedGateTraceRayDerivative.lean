import Cartan.Lib.FoldedGateJacobiTesting
import Cartan.Lib.FoldedContactNormalVariation
import Cartan.Lib.FoldedLogMeridianModel
import Cartan.Lib.PhysicalGraphPlacement

noncomputable section

open Set (Ioo)
open Filter Topology
open scoped ContDiff

namespace Cartan.FoldedGateTraceRayDerivative

open Folded SharpContinuation FoldedGateJacobiTesting FoldedContactNormalVariation
open FoldedAngularSpliceAssembly FoldedCenterPreparation

def rayError {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (axis : Vec dim) (logq label angle : ℝ) : ℝ :=
  volumeError param sectionMap force axis ![logq, label, angle, 0, 0, 0]

theorem graph_at_sectionBeta {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (param : ℝ) (field : Field ℝ) (logq label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    physicalAngularGraph param sectionMap field (sectionBeta sectionMap logq label) label =
      sample param sectionMap logq label (field logq label) := by
  have closed : label ∈ labels := ⟨by linarith [Real.pi_pos, inside.1], inside.2.le⟩
  obtain ⟨_, positive, square⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq closed
  have inverse := FoldedLogMeridianModel.log_of_level positive square
  unfold FoldedEndpointRadialWeights.logRadius at inverse
  dsimp only [physicalAngularGraph, sample, center]
  rw [inverse]

theorem parallelWeight_smooth (param : ℝ) (sectionMap : Field (Vec 4)) (logq label : ℝ) :
    ContDiff ℝ ∞ (parallelWeight param sectionMap logq label) := by
  unfold parallelWeight ratio
  fun_prop

theorem sample_angle_smooth (param : ℝ) (sectionMap : Field (Vec 4)) (logq label : ℝ) :
    ContDiff ℝ ∞ (sample param sectionMap logq label) := by
  let radius := Real.sqrt (1 - (center param sectionMap logq label 2) ^ 2)
  let points := sectionSlice sectionMap
  have angular : ContDiff ℝ ∞ (parallelSlice points logq label) := by
    unfold parallelSlice
    fun_prop
  exact FoldedLogMeridianModel.insert.contDiff.comp
    ((angular.const_smul radius).prodMk
      (contDiff_const (c := center param sectionMap logq label 2)))

theorem flux_eq {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (axis : Vec dim) (logq label angle : ℝ) :
    parallelWeight param sectionMap logq label angle * force (meridianPoint axis (sample param sectionMap logq label angle)) =
      rayError param sectionMap force axis logq label angle +
        Real.sqrt (1 - (center param sectionMap logq label 2) ^ 2) * FoldedAngularSpliceAssembly.trace dim param sectionMap logq label := by
  let radius := Real.sqrt (1 - (center param sectionMap logq label 2) ^ 2)
  let stretch := ratio param sectionMap logq label angle
  let sampled := force (meridianPoint axis (sample param sectionMap logq label angle))
  let original := FoldedAngularSpliceAssembly.trace dim param sectionMap logq label
  change radius * stretch * sampled = radius * (stretch * sampled - original) + radius * original
  ring

theorem rayError_smooth {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4)) {force : Vec (dim + 6) → ℝ}
    (smoothForce : ContDiff ℝ ∞ force) {axis : Vec dim} (unit : ‖axis‖ = 1) (logq label : ℝ) :
    ContDiff ℝ ∞ (rayError param sectionMap force axis logq label) := by
  have sampled := smoothForce.comp ((PhysicalGraphPlacement.meridian axis unit).toContinuousLinearMap.contDiff.comp
    (sample_angle_smooth param sectionMap logq label))
  let base := Real.sqrt (1 - (center param sectionMap logq label 2) ^ 2) *
    FoldedAngularSpliceAssembly.trace dim param sectionMap logq label
  have replace : rayError param sectionMap force axis logq label = fun angle => parallelWeight param sectionMap logq label angle *
      force (meridianPoint axis (sample param sectionMap logq label angle)) - base :=
    funext fun angle => eq_sub_of_add_eq (flux_eq param sectionMap force axis logq label angle).symm
  rw [replace]
  exact ((parallelWeight_smooth param sectionMap logq label).mul sampled).sub contDiff_const

theorem weighted_graphTrace_rate {dim : ℕ} {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {force : Vec (dim + 6) → ℝ} (smoothForce : ContDiff ℝ ∞ force) {time : ℝ} {map : SphereMap dim}
    {height : Field ℝ} (solution : Solution dim sectionMap force time map height) (speed : Field ℝ)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (logq label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6))
    (rate : HasDerivAt (fun amp : ℝ => traceResidual dim sectionMap force time axis
      (sectionBeta sectionMap logq label) label (height + amp • speed)) 0 0) :
    HasDerivAt (fun amp : ℝ => parallelWeight (parameter dim) sectionMap logq label
      ((height + amp • speed) logq label) * graphTrace dim sectionMap (height + amp • speed) logq label)
      ((1 - time) * (deriv (rayError (parameter dim) sectionMap force axis logq label) (height logq label) *
        speed logq label)) 0 := by
  let param := parameter dim
  let beta := sectionBeta sectionMap logq label
  let path := fun amp : ℝ => height + amp • speed
  let angle := fun amp : ℝ => (path amp) logq label
  let residual := fun amp : ℝ => traceResidual dim sectionMap force time axis beta label (path amp)
  let weight := parallelWeight param sectionMap logq label
  let err := rayError param sectionMap force axis logq label
  let base := Real.sqrt (1 - (center param sectionMap logq label 2) ^ 2) * FoldedAngularSpliceAssembly.trace dim param sectionMap logq label
  have closed : label ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have interiorSite : interior beta label := ⟨(FoldedSquareInverse.sectionBeta_facts buffer logq closed).1, inside⟩
  have zero : residual 0 = 0 := by simpa [residual, path, traceResidual] using sub_eq_zero.mpr (solution.trace beta label interiorSite axis unit)
  have atZero : angle 0 = height logq label := by simp [angle, path]
  have angleRate : HasDerivAt angle (speed logq label) 0 :=
    (hasDerivAt_mul_const (speed logq label)).const_add (height logq label)
  have wd := ((parallelWeight_smooth param sectionMap logq label).differentiable (by simp) (angle 0)).hasDerivAt.comp 0 angleRate
  have ed := ((rayError_smooth param sectionMap smoothForce unit logq label).differentiable (by simp) (angle 0)).hasDerivAt.comp 0 angleRate
  have product := (wd.mul (show HasDerivAt residual 0 0 from rate)).add ((ed.add_const base).const_mul (1 - time))
  apply HasDerivAt.congr_of_eventuallyEq (by simpa only [zero, zero_mul, mul_zero, add_zero, zero_add, atZero] using product)
  apply Filter.Eventually.of_forall
  intro amp
  change weight (angle amp) * graphTrace dim sectionMap (path amp) logq label =
    weight (angle amp) * residual amp + (1 - time) * (err (angle amp) + base)
  rw [← flux_eq param sectionMap force axis logq label (angle amp)]
  dsimp only [residual, traceResidual, graphTrace, beta]
  rw [graph_at_sectionBeta buffer param (path amp) logq label inside]
  dsimp only [angle, weight, param]
  ring

end Cartan.FoldedGateTraceRayDerivative
