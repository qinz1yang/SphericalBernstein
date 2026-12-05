import Cartan.Lib.FoldedBindingWallFactors
import Cartan.Lib.FoldedContactDensitySmoothEval
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedBindingMeridianGram

open Folded FoldedCenterPreparation FoldedSignedParallelCoordinates FoldedSignedAxialSlice
open FoldedPhysicalParallelCoordinates FoldedBindingWallFactors FoldedContactDensitySmoothEval

abbrev Jet := (ℝ × ℝ) × ℝ × (ℝ × ℝ)

def position (jet : Jet) : Parameter := (jet.1.1, jet.1.2, jet.2.1)

def surface (points : Field (Vec 3)) (pos : Parameter) := parallelSlice points pos.1 pos.2.1 pos.2.2

def timeColumn (points : Field (Vec 3)) (param : ℝ) (jet : Jet) :=
  timeRate param jet.1.1 • (deriv (fun time => parallelSlice points time jet.1.2 jet.2.1) jet.1.1 +
    jet.2.2.1 • deriv (parallelSlice points jet.1.1 jet.1.2) jet.2.1)

def gramRoot (points : Field (Vec 3)) (param : ℝ) (jet : Jet) :=
  let velocity := timeColumn points param jet
  let tangent := angularColumn points jet.1 jet.2.1 jet.2.2.2
  √((1 + ‖velocity‖ ^ 2) * ‖tangent‖ ^ 2 - ⟪velocity, tangent⟫_ℝ ^ 2)

theorem angularColumn_ne_of_rank {points : Field (Vec 3)} {axis label height : ℝ} (slope : ℝ)
    (smooth : DifferentiableAt ℝ (chart points) (axis, label, height))
    (rank : Injective (fderiv ℝ (chart points) (axis, label, height))) :
    angularColumn points (axis, label) height slope ≠ 0 := by
  let linear := fderiv ℝ (chart points) (axis, label, height)
  have labelLine := smooth.hasFDerivAt.comp_hasDerivAt (f := fun arg : ℝ => (axis, arg, height)) label
    ((hasDerivAt_const label axis).prodMk ((hasDerivAt_id' label).prodMk (hasDerivAt_const label height)))
  have heightLine := smooth.hasFDerivAt.comp_hasDerivAt (f := fun arg : ℝ => (axis, label, arg)) height
    ((hasDerivAt_const height axis).prodMk ((hasDerivAt_const height label).prodMk (hasDerivAt_id' height)))
  have first : linear (0, 1, 0) = (0, deriv (fun arg => parallelSlice points axis arg height) label) :=
    Prod.ext (((ContinuousLinearMap.fst ℝ ℝ (Vec 3)).hasFDerivAt.comp_hasDerivAt label labelLine).unique
      (hasDerivAt_const label axis))
      ((ContinuousLinearMap.snd ℝ ℝ (Vec 3)).hasFDerivAt.comp_hasDerivAt label labelLine).deriv.symm
  have second : linear (0, 0, 1) = (0, deriv (parallelSlice points axis label) height) :=
    Prod.ext (((ContinuousLinearMap.fst ℝ ℝ (Vec 3)).hasFDerivAt.comp_hasDerivAt height heightLine).unique
      (hasDerivAt_const height axis))
      ((ContinuousLinearMap.snd ℝ ℝ (Vec 3)).hasFDerivAt.comp_hasDerivAt height heightLine).deriv.symm
  have column : linear ((0, 1, 0) + slope • (0, 0, 1)) = (0, angularColumn points (axis, label) height slope) := by
    rw [map_add, map_smul, first, second]
    exact Prod.ext (by simp) rfl
  intro vanishes
  have equal : (0, 1, 0) + slope • (0, 0, 1) = (0 : Parameter) := by
    apply rank
    change linear _ = linear 0
    rw [column, vanishes, map_zero]
    rfl
  simpa using congrArg (fun arg : Parameter => arg.2.1) equal

theorem gramRoot_smooth {points : Field (Vec 3)} {param : ℝ} (positive : 0 < param) {jet : Jet}
    (smooth : ContDiffAt ℝ ∞ (surface points) (position jet))
    (nonzero : angularColumn points jet.1 jet.2.1 jet.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (gramRoot points param) jet := by
  let vertical := fun arg : Jet => deriv (parallelSlice points arg.1.1 arg.1.2) arg.2.1
  have vs : ContDiffAt ℝ ∞ vertical jet := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun (arg : Jet) => parallelSlice points arg.1.1 arg.1.2)
      (input := show ContDiffAt ℝ ∞ (fun arg : Jet => arg.2.1) jet by fun_prop)
    exact smooth.comp (f := fun pair : Jet × ℝ => (pair.1.1.1, pair.1.1.2, pair.2)) (jet, jet.2.1) (by fun_prop)
  let radial := fun arg : Jet => deriv (fun time => parallelSlice points time arg.1.2 arg.2.1) arg.1.1
  have rs : ContDiffAt ℝ ∞ radial jet := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun (arg : Jet) time => parallelSlice points time arg.1.2 arg.2.1)
      (input := show ContDiffAt ℝ ∞ (fun arg : Jet => arg.1.1) jet by fun_prop)
    exact smooth.comp (f := fun pair : Jet × ℝ => (pair.2, pair.1.1.2, pair.1.2.1)) (jet, jet.1.1) (by fun_prop)
  let angular := fun arg : Jet => deriv (fun label => parallelSlice points arg.1.1 label arg.2.1) arg.1.2
  have angularReg : ContDiffAt ℝ ∞ angular jet := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun (arg : Jet) label => parallelSlice points arg.1.1 label arg.2.1)
      (input := show ContDiffAt ℝ ∞ (fun arg : Jet => arg.1.2) jet by fun_prop)
    exact smooth.comp (f := fun pair : Jet × ℝ => (pair.1.1.1, pair.2, pair.1.2.1)) (jet, jet.1.2) (by fun_prop)
  have rateReg : ContDiffAt ℝ ∞ (fun arg : Jet => timeRate param arg.1.1) jet := by
    unfold timeRate
    fun_prop (disch := positivity)
  have velocityReg : ContDiffAt ℝ ∞ (timeColumn points param) jet :=
    rateReg.smul (rs.add ((show ContDiffAt ℝ ∞ (fun arg : Jet => arg.2.2.1) jet by fun_prop).smul vs))
  let tangent := fun arg : Jet => angularColumn points arg.1 arg.2.1 arg.2.2.2
  have tangentReg : ContDiffAt ℝ ∞ tangent jet :=
    angularReg.add ((show ContDiffAt ℝ ∞ (fun arg : Jet => arg.2.2.2) jet by fun_prop).smul vs)
  have bound := real_inner_mul_inner_self_le (timeColumn points param jet) (tangent jet)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at bound
  have positiveGram : 0 < (1 + ‖timeColumn points param jet‖ ^ 2) * ‖tangent jet‖ ^ 2 -
      ⟪timeColumn points param jet, tangent jet⟫_ℝ ^ 2 := by
    nlinarith only [bound, sq_pos_of_pos (norm_pos_iff.mpr (show tangent jet ≠ 0 from nonzero))]
  exact ((((contDiffAt_const (c := (1 : ℝ))).add (velocityReg.norm_sq ℝ)).mul (tangentReg.norm_sq ℝ)).sub
    ((velocityReg.inner ℝ tangentReg).pow 2)).sqrt positiveGram.ne'

private theorem surface_smooth {points : Field (Vec 3)} {pos : Parameter}
    (pointReg : ContDiffAt ℝ ∞ (uncurry points) (pos.1, pos.2.1))
    (normalReg : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (pos.1, pos.2.1)) :
    ContDiffAt ℝ ∞ (surface points) pos := by
  let project := fun arg : Parameter => (arg.1, arg.2.1)
  have projectReg : ContDiffAt ℝ ∞ project pos := contDiffAt_fst.prodMk (contDiffAt_fst.comp pos contDiffAt_snd)
  have angleReg : ContDiffAt ℝ ∞ (fun arg : Parameter => arg.2.2) pos := by fun_prop
  exact (angleReg.cos.smul (pointReg.comp (f := project) pos projectReg)).add
    (angleReg.sin.smul (normalReg.comp (f := project) pos projectReg))

theorem prepared_gram {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {jet : Jet}
    (valid : jet.1.2 ∈ FoldedSquareTube.labels) (height : |jet.2.1| ≤ 1 / 2 ^ 18) :
    ContDiffAt ℝ ∞ (gramRoot (sectionSlice (roundSection data rows)) param) jet := by
  let base : Parameter := (timeAxis jet.1.1, jet.1.2, jet.2.1)
  have chartData := FoldedCompactChartRecovery.signed_chart_regular tube rows cap buffer base
    ((timeAxis_sq jet.1.1).trans_lt (FoldedSquareInverse.logSquare_mem jet.1.1).2) valid height
  have chartReg := chartData.1.self_of_nhds
  apply gramRoot_smooth (jet := jet) positive
  · apply surface_smooth
    · exact (FoldedEndpointAngularFrame.log_slice tube (fun band => (cap band).1) buffer jet.1.1 valid).1
    · exact (FoldedEndpointAngularFrame.log_normal tube (fun band => (cap band).1) buffer jet.1.1 valid).1
  · unfold angularColumn
    rw [parallel_log]
    exact angularColumn_ne_of_rank jet.2.2.2 (chartReg.differentiableAt (by simp)) chartData.2

def areaFactor (data : MovingData) (rows : BandRows) (param : ℝ) (jet : Jet) :=
  timeWeight param jet.1.1 / timeRate param jet.1.1 * gramRoot (sectionSlice (roundSection data rows)) param jet *
    gapFactor data rows (position jet)

theorem density_factorization (data : MovingData) (rows : BandRows) (param : ℝ) (jet : Jet) :
    contactDensity (sectionSlice (roundSection data rows)) param jet.1.1 jet.1.2 jet.2.1 jet.2.2.1 jet.2.2.2 =
      (FoldedBindingContactGerms.wall - jet.1.2) * areaFactor data rows param jet := by
  let points := sectionSlice (roundSection data rows)
  change timeWeight param jet.1.1 / timeRate param jet.1.1 * gramRoot points param jet *
    (∏ index : Fin 3, sliceGap (parallelSlice points jet.1.1 jet.1.2 jet.2.1) index) = _
  rw [show (∏ index : Fin 3, sliceGap (parallelSlice points jet.1.1 jet.1.2 jet.2.1) index) = _ from
    gap_factorization data rows jet.1.1 jet.1.2 jet.2.1]
  change _ = (FoldedBindingContactGerms.wall - jet.1.2) *
    (timeWeight param jet.1.1 / timeRate param jet.1.1 * gramRoot points param jet * gapFactor data rows (jet.1.1, jet.1.2, jet.2.1))
  ring

end Cartan.FoldedBindingMeridianGram
