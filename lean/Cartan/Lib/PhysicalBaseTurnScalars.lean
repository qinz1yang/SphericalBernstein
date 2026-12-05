import Cartan.Lib.FoldedBindingPolynomials
import Cartan.Lib.FittedSquareModel

noncomputable section

open Set Polynomial Finset
open scoped ContDiff

namespace Cartan.PhysicalBaseTurnScalars

open FoldedBindingPolynomials

def factor (center : PhysicalCenter) (pos : ℝ × ℝ) : ℝ :=
  ∑ band : Fin 16, (stretch center.turnStretch pos.1)⁻¹ ^ (3 * band.val + 3) *
    radialRowAt center.baseStretch (center.base.turn band) pos.1 *
    homogeneous band.val (turnPoly band.val).coeff pos

theorem factorization (center : PhysicalCenter) (radial angular : ℝ) :
    turnField center.baseStretch center.turnStretch center.base radial angular =
      radial ^ 3 * factor center (radial, radial ^ 3 * angular) := by
  unfold turnField factor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro band _
  dsimp only
  rw [homogeneous_eq, ← eval_eq_sum_range' (Nat.lt_succ_of_le (turnPoly_degree band.val)), turnPoly_eval]
  simp only [native, div_eq_mul_inv, mul_pow, pow_add]
  ring

theorem row_smooth {scale radial : ℝ} (positive : 0 < scale) (member : radial ∈ Icc (0 : ℝ) 1)
    (row : List ℚ) : ContDiffAt ℝ ∞ (radialRowAt scale row) radial := by
  have denominator := (FittedSquareModel.stretch_positive positive member).ne'
  have nativeSmooth : ContDiffAt ℝ ∞ (native scale) radial := by
    unfold native stretch at *
    fun_prop (disch := assumption)
  have chebSmooth := MovingSplineSpans.cheb_smooth
  unfold radialRowAt
  fun_prop

theorem factor_smooth {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (pos : ℝ × ℝ) (member : pos.1 ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ (factor center) pos := by
  have basePos : (0 : ℝ) < center.baseStretch := by exact_mod_cast bounds.1.1
  have turnPos : (0 : ℝ) < center.turnStretch := by exact_mod_cast bounds.1.2.1
  have denominator := (FittedSquareModel.stretch_positive turnPos member).ne'
  have rows (band : Fin 16) := row_smooth basePos member (center.base.turn band)
  have hh := homogeneous_smooth
  unfold factor
  fun_prop (disch := assumption) [stretch]

def along (cubic coeff : ℝ) := 1 - cubic ^ 2 * coeff
def across (radial cubic coeff : ℝ) := radial * cubic * coeff
def radicand (radial cubic coeff : ℝ) := 1 + cubic ^ 2 * (radial ^ 3 - cubic ^ 2) * coeff ^ 2
def gapTerm (radial cubic coeff : ℝ) := 1 - 3 * cubic ^ 2 * coeff +
  cubic ^ 2 * (radial ^ 3 - cubic ^ 2) * coeff ^ 2 * (cubic ^ 2 * coeff - 3)

theorem factor_at_angle (center : PhysicalCenter) (radius wave : ℝ) :
    turnField center.baseStretch center.turnStretch center.base (radius ^ 2) (wave ^ 2) =
      (radius ^ 2) ^ 3 * factor center (radius ^ 2, (radius ^ 3 * wave) ^ 2) := by
  rw [factorization, show (radius ^ 2) ^ 3 * wave ^ 2 = (radius ^ 3 * wave) ^ 2 by ring]

theorem gap_positive {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (beta label : ℝ) : let radius := Real.sin beta; let wave := Real.sin (3 * label)
    0 < gapTerm (radius ^ 2) (radius ^ 3 * wave)
      (factor center (radius ^ 2, (radius ^ 3 * wave) ^ 2)) := by
  dsimp only
  have result := (bounds.2.2.1 (Real.sin beta ^ 2) ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
    (Real.sin (3 * label) ^ 2) ⟨sq_nonneg _, Real.sin_sq_le_one _⟩).2.1
  rw [factor_at_angle] at result
  unfold gapTerm
  linarith only [result]

theorem radicand_at_angle (radius label coeff : ℝ) :
    radicand (radius ^ 2) (radius ^ 3 * Real.sin (3 * label)) coeff =
      1 + (Real.sin (3 * label) * Real.cos (3 * label) * ((radius ^ 2) ^ 3 * coeff)) ^ 2 := by
  unfold radicand
  linear_combination -radius ^ 12 * coeff ^ 2 * Real.sin (3 * label) ^ 2 *
    Real.sin_sq_add_cos_sq (3 * label)

end Cartan.PhysicalBaseTurnScalars
