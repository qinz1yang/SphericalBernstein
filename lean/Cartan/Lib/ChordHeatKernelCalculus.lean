import Cartan.Lib.PhysicalChordGauge
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open Cartan.PhysicalChordGauge
open scoped InnerProductSpace

namespace Cartan.ChordHeatKernelCalculus

variable {amb : ℕ}

def kernel (half : ℕ) (anchor : Vec amb) (scale : ℝ) (point : Vec amb) : ℝ :=
  peak half scale * Real.exp (-(‖point - anchor‖ ^ 2) / (4 * scale))

def speed (half : ℕ) (anchor : Vec amb) (scale : ℝ) (point : Vec amb) : ℝ :=
  kernel half anchor scale point * ((‖point - anchor‖ / (2 * scale)) ^ 2 - half / scale)

theorem kernel_pos (half : ℕ) (anchor point : Vec amb) {scale : ℝ} (pos : 0 < scale) :
    0 < kernel half anchor scale point := by unfold kernel peak; positivity

theorem kernel_smooth (half : ℕ) (anchor : Vec amb) (scale : ℝ) (order : WithTop ℕ∞) :
    ContDiff ℝ order (kernel half anchor scale) := by
  unfold kernel
  have square : ContDiff ℝ order (fun point : Vec amb => ‖point - anchor‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  fun_prop (disch := assumption)

theorem kernel_time (half : ℕ) (anchor point : Vec amb) {scale : ℝ} (pos : 0 < scale) :
    HasDerivAt (fun time => kernel half anchor time point) (speed half anchor scale point) scale := by
  have base := (hasDerivAt_id scale).const_mul (4 * Real.pi)
  have nonzero : 4 * Real.pi * scale ≠ 0 := by positivity
  have timeDer := ((hasDerivAt_const scale (1 : ℝ)).div (base.pow half) (pow_ne_zero _ nonzero)).mul
    (((hasDerivAt_const scale (-(‖point - anchor‖ ^ 2))).div ((hasDerivAt_id scale).const_mul 4)
      (by positivity)).exp)
  convert timeDer using 1 <;> first | rfl | skip
  unfold speed kernel peak
  simp only [Pi.pow_apply, Pi.div_apply, id_eq, mul_one, zero_mul, zero_sub, one_mul]
  cases half with
  | zero => simp; ring
  | succ index =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp [pos.ne', Real.pi_ne_zero, nonzero] <;> ring

def gradientField (half : ℕ) (anchor : Vec amb) (scale : ℝ) (point : Vec amb) : Vec amb :=
  (-(1 / (2 * scale)) * kernel half anchor scale point) • (point - anchor)

theorem kernel_space (half : ℕ) (anchor point : Vec amb) (scale : ℝ) :
    fderiv ℝ (kernel half anchor scale) point =
      (InnerProductSpace.toDual ℝ (Vec amb)) (gradientField half anchor scale point) := by
  have shift := (hasFDerivAt_id (𝕜 := ℝ) point).sub_const anchor
  have exponent := shift.norm_sq.neg.mul_const (1 / (4 * scale))
  have jet := (exponent.exp.const_mul (peak half scale)).fderiv
  unfold kernel gradientField
  simp only [div_eq_mul_inv, one_mul, Pi.neg_apply, id_eq] at jet ⊢
  rw [jet]
  ext direction
  simp [kernel, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    two_smul, mul_inv_rev, div_eq_mul_inv]
  ring

theorem gradientField_smooth (half : ℕ) (anchor : Vec amb) (scale : ℝ) :
    ContDiff ℝ 1 (gradientField half anchor scale) := by
  unfold gradientField
  have smooth := kernel_smooth half anchor scale 1
  fun_prop

theorem kernel_norm_fderiv (half : ℕ) (anchor point : Vec amb) {scale : ℝ} (pos : 0 < scale) :
    ‖fderiv ℝ (kernel half anchor scale) point‖ =
      kernel half anchor scale point * (‖point - anchor‖ / (2 * scale)) := by
  rw [kernel_space, LinearIsometryEquiv.norm_map, gradientField, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * scale)),
    abs_of_pos (kernel_pos _ _ _ pos)]
  ring

theorem hessian_field (half : ℕ) (anchor point : Vec amb) (scale : ℝ) (first second : Vec amb) :
    fderiv ℝ (fderiv ℝ (kernel half anchor scale)) point first second =
      ⟪fderiv ℝ (gradientField half anchor scale) point first, second⟫_ℝ := by
  let riesz := (InnerProductSpace.toDual ℝ (Vec amb)).toContinuousLinearEquiv.toContinuousLinearMap
  have eqn : fderiv ℝ (kernel half anchor scale) = riesz ∘ gradientField half anchor scale :=
    funext fun base => kernel_space _ _ _ _
  rw [eqn, fderiv_comp point riesz.differentiableAt ((gradientField_smooth _ _ _).differentiable (by decide) point),
    riesz.fderiv]
  rfl

theorem laplacian_field (half : ℕ) (surface : Set (Vec amb)) (anchor point : Vec amb) (scale : ℝ) :
    testLaplacian surface (kernel half anchor scale) point =
      Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold.tangentialDivergenceT surface
        (gradientField half anchor scale) point +
      ⟪gradientField half anchor scale point,
        Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold.meanCurvatureT surface point⟫_ℝ := by
  unfold testLaplacian Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold.tangentialDivergenceT
  simp only [hessian_field, kernel_space, InnerProductSpace.toDual_apply_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

end Cartan.ChordHeatKernelCalculus
