import Cartan.Defs

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.CompactMeridianNormalSelection

private def rows (first second third last : Vec 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![first.ofLp, second.ofLp, third.ofLp, last.ofLp]

private def cross (first second third : Vec 4) : Vec 4 :=
  WithLp.toLp 2 (exteriorNormal ![first.ofLp, second.ofLp, third.ofLp])

private theorem det_rows (first second third last : Vec 4) :
    (rows first second third last).det = inner ℝ (cross first second third) last := by
  rw [Matrix.det_succ_row _ (3 : Fin 4), EuclideanSpace.inner_eq_star_dotProduct]
  simp [rows, cross, exteriorNormal, dotProduct, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  <;> ring

private theorem row_orth (first second third : Vec 4) :
    inner ℝ (cross first second third) first = 0 ∧ inner ℝ (cross first second third) second = 0 ∧
      inner ℝ (cross first second third) third = 0 := by
  simp only [← det_rows]
  exact ⟨Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl,
    Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl,
    Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl⟩

theorem select (first second third vec ray : Vec 4) (unit : ‖vec‖ = 1)
    (perp : inner ℝ vec first = 0 ∧ inner ℝ vec second = 0 ∧ inner ℝ vec third = 0)
    (positive : 0 < inner ℝ vec ray) (oriented : 0 < inner ℝ (direction (cross first second third)) ray) :
    vec = direction (cross first second third) := by
  let raw := cross first second third
  have nz : raw ≠ 0 := by rintro h; change 0 < inner ℝ (direction raw) ray at oriented; simp [h, direction] at oriented
  let size := ‖raw‖
  have sizePos : 0 < size := norm_pos_iff.mpr nz
  let sys := rows first second third raw
  have nonsing : sys.det ≠ 0 := by rw [det_rows, real_inner_self_eq_norm_sq]; exact pow_ne_zero _ sizePos.ne'
  have inner_raw : 0 < inner ℝ raw ray := by
    change 0 < inner ℝ (size⁻¹ • raw) ray at oriented
    rw [real_inner_smul_left] at oriented
    exact pos_of_mul_pos_right oriented (inv_pos.mpr sizePos).le
  obtain ⟨orthA, orthB, orthC⟩ := row_orth first second third
  let factor := inner ℝ vec raw / size^2
  have scalar : vec = factor • raw := by
    apply WithLp.ofLp_injective 2
    apply sys.mulVec_injective_of_det_ne_zero nonsing
    funext index
    have dotEq (left right : Vec 4) : left.ofLp ⬝ᵥ right.ofLp = inner ℝ right left := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change sys index ⬝ᵥ vec.ofLp = sys index ⬝ᵥ (factor • raw).ofLp
    fin_cases index
    · change first.ofLp ⬝ᵥ _ = first.ofLp ⬝ᵥ _
      rw [dotEq, dotEq, real_inner_smul_left, perp.1, orthA, mul_zero]
    · change second.ofLp ⬝ᵥ _ = second.ofLp ⬝ᵥ _
      rw [dotEq, dotEq, real_inner_smul_left, perp.2.1, orthB, mul_zero]
    · change third.ofLp ⬝ᵥ _ = third.ofLp ⬝ᵥ _
      rw [dotEq, dotEq, real_inner_smul_left, perp.2.2, orthC, mul_zero]
    · change raw.ofLp ⬝ᵥ _ = raw.ofLp ⬝ᵥ _
      rw [dotEq, dotEq, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact (div_mul_cancel₀ _ (pow_ne_zero 2 sizePos.ne')).symm
  have sign : 0 < factor := by rw [scalar, real_inner_smul_left] at positive; exact pos_of_mul_pos_left positive inner_raw.le
  have factorOne : factor * size = 1 := by simpa only [scalar, norm_smul, Real.norm_eq_abs, abs_of_pos sign] using unit
  have hf : factor = size⁻¹ := by rw [← one_div, eq_div_iff sizePos.ne']; exact factorOne
  exact scalar.trans (congrArg (fun coeff : ℝ => coeff • raw) hf)

theorem compact_eq {points : Field (Vec 4)} {beta label : ℝ} {vec ray : Vec 4} (unit : ‖vec‖ = 1)
    (radial : inner ℝ vec (points beta label) = 0)
    (along : ∀ index, inner ℝ vec (derivAxis index points beta label) = 0)
    (positive : 0 < inner ℝ vec ray) (oriented : 0 < inner ℝ (compactNormal points beta label) ray) :
    vec = compactNormal points beta label := select _ _ _ _ _ unit ⟨radial, along 0, along 1⟩ positive oriented

end Cartan.CompactMeridianNormalSelection
