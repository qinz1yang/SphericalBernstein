import Cartan.Lib.FoldedContactRegularFrame
import Cartan.Lib.FittedSquareInverse
import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedFittedCenterHessian

open Folded SharpContinuation FoldedContactGram

theorem contact_at_zero {points : Field (Vec 3)} {param time label : ℝ}
    (fr : Frame points param time label) (gaps : ∀ index, sliceGap (points time label) index ≠ 0)
    (labelCos : Real.cos (3 * label) ≠ 0) (value dx dz : ℝ) :
    deriv (deriv (fun amp => contactDensity points param time label (amp * value) (amp * dx) (amp * dz))) 0 =
      (timeWeight param time / timeRate param time * Real.cos (3 * label)) *
        CylinderBranchJetBounds.jetDensity (measureSlice points param time label) (speedRate points param time label)
          0 ![timeRate param time * dx, dz] value := by
  let sl := measureSlice points param time label
  let weight := timeWeight param time / timeRate param time * Real.cos (3 * label)
  let velocity : Coords 2 := ![timeRate param time * dx, dz]
  let scalar := fun amp => FoldedContactFiber.density sl (speedRate points param time label) (amp * value)
    (amp * velocity 0) (amp * velocity 1)
  have pos : ∀ᶠ amp : ℝ in 𝓝 0, 0 < FoldedContactFiber.stretch (sl.curv 0) (amp * value) := by
    have cont : ContinuousAt (fun amp : ℝ => FoldedContactFiber.stretch (sl.curv 0) (amp * value)) 0 := by
      unfold FoldedContactFiber.stretch; fun_prop
    exact cont.tendsto.eventually_const_lt (by simp [FoldedContactFiber.stretch])
  have eqn : (fun amp => contactDensity points param time label (amp * value) (amp * dx) (amp * dz)) =ᶠ[𝓝 0]
      (fun amp => weight * scalar amp) := by
    filter_upwards [pos] with amp ha
    rw [density_eq fr gaps labelCos ha]
    change _ = weight * FoldedContactFiber.density sl _ _ (amp * (timeRate param time * dx)) _
    rw [mul_left_comm (timeRate param time) amp dx]
    rfl
  rw [eqn.deriv.deriv_eq, deriv_const_mul_field', deriv_const_mul_field]
  exact congrArg (weight * ·) (FoldedContactFiber.center_hessian sl _ velocity value fr.positive.ne')

theorem fitted_slice (data : MovingData) (param : ℝ) :
    sectionSlice (roundSection data (fittedRows data param)) = angularSlice data param :=
  funext fun time => FittedSquareLevels.fitted_at_log data param time

theorem fitted_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (site : ℝ × ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (angularSlice data param)) site := by
  let lift := fun arg : ℝ × ℝ => (FoldedSlice.targetLevel arg.1, arg.2)
  have level : FoldedSlice.targetLevel site.1 ∈ Ioo (0 : ℝ) 1 := FoldedSlice.targetLevel_mem _
  have ld : ContDiffAt ℝ 2 lift site := by
    dsimp [lift, FoldedSlice.targetLevel]; fun_prop (disch := positivity)
  obtain ⟨coord, smooth, germ⟩ := FittedSquareInverse.local_chart tube ⟨level.1.le,level.2⟩ site.2
  apply (smooth.comp (f := lift) site ld).congr_of_eventuallyEq
  filter_upwards [ld.continuousAt.tendsto germ] with arg h
  exact ((congrFun (FittedSquareLevels.fitted_at_log data param arg.1) arg.2).symm.trans
    (h (FoldedSlice.targetLevel_mem arg.1).1.le))

theorem fitted_frame {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {time label : ℝ}
    (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) : Frame (angularSlice data param) param time label := by
  apply FoldedContactRegularFrame.of_regular param (fitted_smooth tube (time,label))
  · apply Eventually.of_forall
    intro arg
    rw [← FittedSquareLevels.fitted_at_log]
    exact FittedSquareLevels.fitted_unit tube ⟨(FoldedSlice.targetLevel_mem _).1.le,
      (FoldedSlice.targetLevel_mem _).2⟩ _
  · have sheet := (tube.regular time label 0 inside (by norm_num)).1
    exact norm_pos_iff.mp sheet.1

theorem fitted_center_eq (data : MovingData) (param : ℝ) (tube : BufferedTube data param) (test : chamberTests) :
    areaHessian param (roundSection data (fittedRows data param)) 0 test = shiftedIntegral data param 0 test := by
  unfold areaHessian shiftedIntegral
  rw [fitted_slice]
  apply integral_congr_ae
  filter_upwards [] with time
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro label hl
  have regular := tube.regular time label 0 hl (by norm_num)
  have cs : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hl.1, Real.pi_pos], by linarith [hl.2]⟩
  have zero (axis : Fin 2) : derivAxis axis (0 : Field ℝ) time label = 0 := by simp [derivAxis]
  dsimp only
  simp only [zero, Pi.zero_apply, zero_add, CylinderBranchJetBounds.shiftedForm_eval]
  rw [contact_at_zero (fitted_frame tube hl) (fun index => (regular.1.2.2.1 index).ne') cs.ne']
  unfold testField speedRate
  ring

end Cartan.FoldedFittedCenterHessian
