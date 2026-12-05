import Cartan.Lib.CellSchurMoments

noncomputable section

open Set

namespace Cartan.UnitCellCoefficientRegularity

abbrev square : Set (ℝ × ℝ) := {point | unitSquare point.1 point.2}

def Regular (entry : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn entry square ∧
    ∃ bound : ℝ, ∀ time angle, unitSquare time angle → |entry (time, angle)| ≤ bound

theorem Regular.of_continuous {entry : ℝ × ℝ → ℝ} (continuous : Continuous entry) : Regular entry := by
  have compact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨bound, boundOn⟩ := compact.exists_bound_of_continuousOn continuous.continuousOn
  refine ⟨continuous.continuousOn, bound, fun time angle inside => ?_⟩
  exact boundOn (time, angle) ⟨Ioo_subset_Icc_self inside.1, Ioo_subset_Icc_self inside.2⟩

theorem Regular.congr {original entry : ℝ × ℝ → ℝ} (regular : Regular original)
    (equal : EqOn entry original square) : Regular entry := by
  obtain ⟨continuous, bound, boundOn⟩ := regular
  refine ⟨continuous.congr equal, bound, fun time angle inside => ?_⟩
  rw [equal (show (time, angle) ∈ square from inside)]
  exact boundOn time angle inside

theorem Regular.add {first second : ℝ × ℝ → ℝ} (left : Regular first) (right : Regular second) :
    Regular (fun point => first point + second point) := by
  obtain ⟨contLeft, boundLeft, onLeft⟩ := left
  obtain ⟨contRight, boundRight, onRight⟩ := right
  exact ⟨contLeft.add contRight, boundLeft + boundRight, fun time angle inside =>
    (abs_add_le ..).trans (add_le_add (onLeft time angle inside) (onRight time angle inside))⟩

theorem Regular.neg {entry : ℝ × ℝ → ℝ} (regular : Regular entry) :
    Regular (fun point => -entry point) := by
  obtain ⟨continuous, bound, boundOn⟩ := regular
  exact ⟨continuous.neg, bound, fun time angle inside => (abs_neg _).le.trans (boundOn time angle inside)⟩

theorem Regular.sub {first second : ℝ × ℝ → ℝ} (left : Regular first) (right : Regular second) :
    Regular (fun point => first point - second point) := by
  simpa only [sub_eq_add_neg] using left.add right.neg

theorem Regular.mul {first second : ℝ × ℝ → ℝ} (left : Regular first) (right : Regular second) :
    Regular (fun point => first point * second point) := by
  obtain ⟨contLeft, boundLeft, onLeft⟩ := left
  obtain ⟨contRight, boundRight, onRight⟩ := right
  refine ⟨contLeft.mul contRight, boundLeft * boundRight, fun time angle inside => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (onLeft time angle inside) (onRight time angle inside) (abs_nonneg _)
    ((abs_nonneg _).trans (onLeft time angle inside))

theorem Regular.div_const {entry : ℝ × ℝ → ℝ} (regular : Regular entry) (divisor : ℝ) :
    Regular (fun point => entry point / divisor) := by
  simpa only [div_eq_mul_inv] using regular.mul (Regular.of_continuous (continuous_const (y := divisor⁻¹)))

theorem regularFormOf {density : (ℝ × ℝ) → Coords 2 → ℝ → ℝ}
    (regular : ∀ velocity value, Regular (fun point => density point velocity value)) :
    CellSchurMoments.regularCoefficients (fun time angle => formOf (density (time, angle))) := by
  let axisUnit (axis : Fin 2) : Coords 2 := Pi.single axis 1
  refine ⟨fun row col => ?_, fun axis => ?_, (regular 0 1).neg⟩
  · exact (((regular (axisUnit row + axisUnit col) 0).sub (regular (axisUnit row) 0)).sub
      (regular (axisUnit col) 0)).div_const 2
  · exact (((regular (axisUnit axis) 1).sub (regular (axisUnit axis) 0)).sub (regular 0 1)).div_const 2

end Cartan.UnitCellCoefficientRegularity
