import Cartan.Lib.FoldedBindingPolynomials
import Cartan.Lib.FittedSquareModel

noncomputable section

open Polynomial Set
open scoped ContDiff

namespace Cartan.PhysicalFoldedTurnFactor

open FoldedBindingPolynomials

def factor (first second : ℝ) (base : FoldedBase) (pos : ℝ × ℝ) : ℝ :=
  ∑ band : Fin 16, (stretch second pos.1)⁻¹ ^ (3 * band.val + 3) *
    radialRowAt first (base.turn band) pos.1 * homogeneous band.val (turnPoly band.val).coeff pos

theorem turn_eq (first second : ℝ) (base : FoldedBase) (radial angular : ℝ) :
    turnField first second base radial angular =
      radial ^ 3 * factor first second base (radial, radial ^ 3 * angular) := by
  unfold turnField factor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro band _
  dsimp only
  rw [homogeneous_eq, ← eval_eq_sum_range' (Nat.lt_succ_of_le (turnPoly_degree band.val)), turnPoly_eval]
  simp only [native, div_eq_mul_inv, mul_pow, pow_add]
  ring

theorem row_regular {scale radial : ℝ} (positive : 0 < scale) (inside : radial ∈ Icc 0 1)
    (row : List ℚ) : ContDiffAt ℝ ∞ (radialRowAt scale row) radial := by
  have den := FittedSquareModel.stretch_positive positive inside
  have coord : ContDiffAt ℝ ∞ (native scale) radial :=
    contDiffAt_id.div (by unfold stretch; fun_prop) den.ne'
  have polys := MovingSplineSpans.cheb_smooth
  unfold radialRowAt
  fun_prop

theorem factor_regular {first second : ℝ} (first_pos : 0 < first) (second_pos : 0 < second)
    (base : FoldedBase) (pos : ℝ × ℝ) (inside : pos.1 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (factor first second base) pos := by
  have den := (FittedSquareModel.stretch_positive second_pos inside).ne'
  have stretchSmooth : ContDiff ℝ ∞ (stretch second) := by unfold stretch; fun_prop
  have rows := row_regular first_pos inside
  have polys := homogeneous_smooth
  unfold factor
  fun_prop (disch := assumption)

end Cartan.PhysicalFoldedTurnFactor
