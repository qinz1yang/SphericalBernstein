import Cartan.Lib.FoldedFittedCenterHessian
import Cartan.Lib.FoldedChamberHessianFiber

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedHessianMeridianJet

open FoldedChamberHessianFiber FoldedContactFrameCalculus

abbrev Site := ℝ × ℝ

def entries (points : Field (Vec 3)) (param : ℝ) (site : Site) : Fin 5 → ℝ :=
  let sl := measureSlice points param site.1 site.2
  ![sl.length, sl.drift, sl.speed, sl.curv 0, (dataAt points param site.1 site.2).gradient]

theorem axis_germ {Value : Type*} [NormedAddCommGroup Value] [NormedSpace ℝ Value]
    {left right : Field Value} {site : Site}
    (eq : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) (axis : Fin 2) :
    Function.uncurry (derivAxis axis left) =ᶠ[𝓝 site] Function.uncurry (derivAxis axis right) := by
  filter_upwards [eventually_eventually_nhds.mpr eq] with arg localEq
  by_cases hx : axis = 0
  · have along : ContinuousAt (fun time : ℝ => (time,arg.2)) arg.1 := by fun_prop
    have line : (left · arg.2) =ᶠ[𝓝 arg.1] (right · arg.2) := along.tendsto localEq
    simpa only [Function.uncurry, derivAxis, ite_eq_left hx] using line.deriv_eq
  · have along : ContinuousAt (fun label : ℝ => (arg.1,label)) arg.2 := by fun_prop
    have line : left arg.1 =ᶠ[𝓝 arg.2] right arg.1 := along.tendsto localEq
    simpa only [Function.uncurry, derivAxis, ite_eq_right hx] using line.deriv_eq

theorem entries_germ {left right : Field (Vec 3)} {site : Site} (param : ℝ)
    (eq : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) :
    entries left param =ᶠ[𝓝 site] entries right param := by
  have ang := axis_germ eq 1
  have rad := axis_germ eq 0
  have acc := axis_germ ang 1
  have normal : Function.uncurry (sliceNormal left) =ᶠ[𝓝 site] Function.uncurry (sliceNormal right) := by
    filter_upwards [eq,ang] with arg hx ht
    change left arg.1 arg.2 = right arg.1 arg.2 at hx
    change derivAxis 1 left arg.1 arg.2 = derivAxis 1 right arg.1 arg.2 at ht
    simp only [Function.uncurry, sliceNormal, hx, ht]
  let speed (pts : Field (Vec 3)) : Field ℝ := fun time label => (measureSlice pts param time label).speed
  have sameSpeed : Function.uncurry (speed left) =ᶠ[𝓝 site] Function.uncurry (speed right) := by
    filter_upwards [normal,rad] with arg hn hv
    change sliceNormal left arg.1 arg.2 = sliceNormal right arg.1 arg.2 at hn
    change derivAxis 0 left arg.1 arg.2 = derivAxis 0 right arg.1 arg.2 at hv
    simp only [Function.uncurry, speed, measureSlice, hn, hv]
  filter_upwards [ang,rad,acc,normal,sameSpeed,axis_germ sameSpeed 1] with arg ht hv ha hn hs hd
  change derivAxis 1 left arg.1 arg.2 = _ at ht
  change derivAxis 0 left arg.1 arg.2 = _ at hv
  change derivAxis 1 (derivAxis 1 left) arg.1 arg.2 = _ at ha
  change sliceNormal left arg.1 arg.2 = _ at hn
  change deriv (speed left arg.1) arg.2 = deriv (speed right arg.1) arg.2 at hd
  change deriv (fun label => (measureSlice left param arg.1 label).speed) arg.2 = _ at hd
  dsimp only [entries, dataAt]
  rw [hd]
  simp only [measureSlice, ht, hv, hn, ha, Fin.cons_zero]
  rfl

variable {Base Value : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Value] [NormedSpace ℝ Value]

abbrev fiberField (field : Base × Site → Value) (base : Base) : Field Value := Function.curry (field ∘ (base, ·))

theorem axis_joint {field : Base × Site → Value} {site : Base × Site} (axis : Fin 2)
    {order : ℕ} (smooth : ContDiffAt ℝ ((order : WithTop ℕ∞) + 1) field site) :
    ContDiffAt ℝ order (fun arg : Base × Site => derivAxis axis (fiberField field arg.1) arg.2.1 arg.2.2) site := by
  let vec : Base × Site := (0,axisVector axis)
  have good := smooth.fderiv_right_succ.clm_apply (contDiffAt_const (c := vec))
  apply good.congr_of_eventuallyEq
  filter_upwards [smooth.eventually (by simp)] with arg regular
  have incl : HasFDerivAt (fun pos : Site => (arg.1,pos)) (ContinuousLinearMap.inr ℝ Base Site) arg.2 :=
    hasFDerivAt_prodMk_right _ _
  have composed := (regular.differentiableAt (by simp)).hasFDerivAt.comp arg.2 incl
  rw [partial_eq (field := fiberField field arg.1) composed.differentiableAt axis]
  exact congrArg (fun lin : Site →L[ℝ] Value => lin (axisVector axis)) composed.fderiv

theorem entries_joint {field : Base × Site → Vec 3} {site : Base × Site} {param : ℝ} (hp : 0 ≤ param)
    (smooth : ContDiffAt ℝ 2 field site)
    (crossNe : crossVec (field site) (derivAxis 1 (fiberField field site.1) site.2.1 site.2.2) ≠ 0)
    (lengthNe : ‖derivAxis 1 (fiberField field site.1) site.2.1 site.2.2‖ ≠ 0) :
    ContinuousAt (fun arg : Base × Site => entries (fiberField field arg.1) param arg.2) site := by
  let sl := fun arg : Base × Site => measureSlice (fiberField field arg.1) param arg.2.1 arg.2.2
  let ang := fun arg : Base × Site => derivAxis 1 (fiberField field arg.1) arg.2.1 arg.2.2
  let rad := fun arg : Base × Site => derivAxis 0 (fiberField field arg.1) arg.2.1 arg.2.2
  let normal := fun arg : Base × Site => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2
  have angDiff : ContDiffAt ℝ 1 ang site := axis_joint (order := 1) 1 smooth
  have radDiff : ContDiffAt ℝ 1 rad site := axis_joint (order := 1) 0 smooth
  have normalDiff : ContDiffAt ℝ 1 normal site := SquareRoundSpatialModel.direction_regular
    (SquarePerturbedInverseChart.cross_regular (smooth.of_le (by decide)) angDiff) crossNe
  have rate : ContDiffAt ℝ 1 (fun arg : Base × Site => timeRate param arg.2.1) site := by
    unfold timeRate; fun_prop (disch := first | positivity | have := Real.exp_pos (2 * site.2.1); positivity)
  have speed : ContDiffAt ℝ 1 (fun arg => (sl arg).speed) site := (rate.smul radDiff).inner ℝ normalDiff
  have len := angDiff.continuousAt.norm
  have drift := ((rate.smul radDiff).inner ℝ angDiff).continuousAt.div (len.pow 2) (pow_ne_zero 2 lengthNe)
  have accel := (axis_joint (field := ang) (order := 0) 1 angDiff).continuousAt
  have curv := (accel.inner normalDiff.continuousAt).div (len.pow 2) (pow_ne_zero 2 lengthNe)
  have grad := (axis_joint (order := 0) 1 speed).continuousAt.div len lengthNe
  apply continuousAt_pi.mpr
  intro index
  fin_cases index
  · exact len
  · exact drift
  · exact speed.continuousAt
  · exact curv
  · exact grad

end Cartan.FoldedHessianMeridianJet
