import Cartan.Defs

noncomputable section

namespace Cartan.PhysicalMeridianMatrixBounds

def energy (metric : SqMat 2) (radial angular : ℝ) :=
  metric 0 0 * radial ^ 2 + 2 * metric 0 1 * radial * angular + metric 1 1 * angular ^ 2

def Controls (metric : SqMat 2) (radius lower upper : ℝ) := ∀ radial angular,
  lower * (radial ^ 2 + radius ^ 2 * angular ^ 2) ≤ energy metric radial angular ∧
  energy metric radial angular ≤ upper * (radial ^ 2 + radius ^ 2 * angular ^ 2)

theorem det_bounds {metric : SqMat 2} {radius lower upper : ℝ} (lo : 0 < lower) (hi : 0 < upper)
    (sym : metric 1 0 = metric 0 1) (control : Controls metric radius lower upper) :
    lower ^ 2 * radius ^ 2 ≤ metric.det ∧ metric.det ≤ upper ^ 2 * radius ^ 2 := by
  have radial := control 1 0
  have angular := control 0 1
  simp [energy] at radial angular
  have positive : 0 < metric 0 0 := lt_of_lt_of_le lo radial.1
  rw [Matrix.det_fin_two, sym]
  constructor
  · have transverse := (control (-metric 0 1) (metric 0 0)).1
    dsimp [energy] at transverse
    have key : lower * radius ^ 2 * metric 0 0 ≤ metric 0 0 * metric 1 1 - metric 0 1 * metric 0 1 := by
      apply le_of_mul_le_mul_left (a := metric 0 0) _ positive
      nlinarith only [transverse, mul_nonneg lo.le (sq_nonneg (metric 0 1))]
    have diag := mul_le_mul_of_nonneg_left radial.1 (mul_nonneg lo.le (sq_nonneg radius))
    linarith only [key, diag]
  · have diag := mul_le_mul radial.2 angular.2 (le_trans (mul_nonneg lo.le (sq_nonneg _)) angular.1) hi.le
    nlinarith only [diag, sq_nonneg (metric 0 1)]

theorem inv_eval {metric : SqMat 2} (sym : metric 1 0 = metric 0 1) (jet : Coords 2) :
    quadratic metric⁻¹ jet = energy metric (jet 1) (-(jet 0)) / metric.det := by
  simp [quadratic, energy, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul, sym]
  ring

theorem coeff_bounds {metric : SqMat 2} {radius lower upper : ℝ} (rad : 0 < radius)
    (lo : 0 < lower) (hi : 0 < upper) (sym : metric 1 0 = metric 0 1)
    (control : Controls metric radius lower upper) :
    0 < metric.det ∧ lower * radius ≤ √metric.det ∧ √metric.det ≤ upper * radius ∧
    ∀ jet : Coords 2, let square := jet 0 ^ 2 + (jet 1 / radius) ^ 2
      (lower / upper ^ 2) * square ≤ quadratic metric⁻¹ jet ∧
      quadratic metric⁻¹ jet ≤ (upper / lower ^ 2) * square := by
  obtain ⟨detLo, detHi⟩ := det_bounds lo hi sym control
  have detPos : 0 < metric.det := lt_of_lt_of_le (by positivity) detLo
  refine ⟨detPos, ?_, ?_, ?_⟩
  · apply (sq_le_sq₀ (mul_nonneg lo.le rad.le) (Real.sqrt_nonneg _)).mp
    rwa [mul_pow, Real.sq_sqrt detPos.le]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hi.le rad.le)).mp
    rwa [Real.sq_sqrt detPos.le, mul_pow]
  · intro jet
    let square := jet 0 ^ 2 + (jet 1 / radius) ^ 2
    have scaled : square * radius ^ 2 = jet 1 ^ 2 + radius ^ 2 * (-(jet 0)) ^ 2 := by
      dsimp [square]; field_simp; ring
    have sqnonneg : 0 ≤ square := by dsimp [square]; positivity
    obtain ⟨dualLo, dualHi⟩ := control (jet 1) (-(jet 0))
    change _ * square ≤ _ ∧ _ ≤ _ * square
    rw [inv_eval sym, le_div_iff₀ detPos, div_le_iff₀ detPos]
    constructor
    · calc
        _ ≤ lower / upper ^ 2 * square * (upper ^ 2 * radius ^ 2) := by gcongr
        _ = lower * (square * radius ^ 2) := by field_simp
        _ ≤ _ := by rwa [scaled]
    · calc
        _ ≤ upper * (square * radius ^ 2) := by rwa [scaled]
        _ = upper / lower ^ 2 * square * (lower ^ 2 * radius ^ 2) := by field_simp
        _ ≤ _ := by gcongr

end Cartan.PhysicalMeridianMatrixBounds
