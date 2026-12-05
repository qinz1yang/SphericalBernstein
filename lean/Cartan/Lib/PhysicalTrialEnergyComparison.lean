import Cartan.Lib.PhysicalTrialQuadrature

noncomputable section

open Real Set Matrix

namespace Cartan.PhysicalTrialEnergyComparison

open PhysicalChamberForms PhysicalTrialQuadrature

def radialWeight (dim : ℕ) (beta : ℝ) := sin beta ^ 4 * cos beta ^ (dim - 1)

theorem radialWeight_bounds {dim : ℕ} (dim_ge : 2 ≤ dim) {beta : ℝ} (hin : beta ∈ Ioo 0 radialEnd) :
    0 ≤ radialWeight dim beta ∧ radialWeight dim beta ≤ 1 ∧ radialWeight dim beta ≤ beta ∧
      radialWeight dim beta ≤ radialEnd - beta := by
  change beta ∈ Ioo 0 (π / 2) at hin
  have hs := (sin_pos_of_pos_of_lt_pi hin.1 (by linarith [hin.2, pi_pos] : beta < π)).le
  have hc := (cos_pos_of_mem_Ioo (show beta ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [hin.1, pi_pos], hin.2⟩)).le
  have hs4 : sin beta ^ 4 ≤ sin beta := calc
    _ = sin beta ^ 3 * sin beta := by ring
    _ ≤ 1 * sin beta := mul_le_mul_of_nonneg_right (pow_le_one₀ hs (sin_le_one _)) hs
    _ = _ := one_mul _
  have hc1 : cos beta ^ (dim - 1) ≤ cos beta := by
    obtain ⟨pred, heq⟩ : ∃ pred, dim - 1 = pred + 1 := ⟨dim - 2, by omega⟩
    rw [heq, pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := pred) hc (cos_le_one _)) hc
  have hrad : radialWeight dim beta ≤ sin beta :=
    (mul_le_of_le_one_right (by positivity) (hc1.trans (cos_le_one _))).trans hs4
  have hrad' : radialWeight dim beta ≤ cos beta :=
    (mul_le_of_le_one_left (pow_nonneg hc _) (hs4.trans (sin_le_one _))).trans hc1
  refine ⟨mul_nonneg (by positivity) (pow_nonneg hc _), hrad.trans (sin_le_one _),
    hrad.trans (sin_le hin.1.le), hrad'.trans ?_⟩
  rw [← Real.sin_pi_div_two_sub]
  exact sin_le (sub_nonneg.mpr hin.2.le)

theorem angle_bounds {label : ℝ} (hin : label ∈ Ioo 0 angleEnd) :
    0 ≤ cos (3 * label) ∧ cos (3 * label) ≤ 1 ∧
      cos (3 * label) * sin (3 * label) ^ 2 ≤ 3 * label ∧
      cos (3 * label) * sin (3 * label) ^ 2 ≤ 3 * (angleEnd - label) := by
  change label ∈ Ioo 0 (π / 6) at hin
  have hlo : 0 < 3 * label := by linarith [hin.1]
  have hhi : 3 * label < π / 2 := by linarith [hin.2]
  have hs := (sin_pos_of_pos_of_lt_pi hlo (by linarith [pi_pos])).le
  have hc := (cos_pos_of_mem_Ioo (show 3 * label ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [pi_pos], hhi⟩)).le
  have hs2 : sin (3 * label) ^ 2 ≤ sin (3 * label) := by
    rw [sq]; exact mul_le_of_le_one_right hs (sin_le_one _)
  refine ⟨hc, cos_le_one _, (mul_le_of_le_one_left (sq_nonneg _) (cos_le_one _)).trans (hs2.trans (sin_le hlo.le)), ?_⟩
  apply (mul_le_of_le_one_right hc (hs2.trans (sin_le_one _))).trans
  rw [← sin_pi_div_two_sub]
  unfold angleEnd
  linarith [(sin_le (sub_nonneg.mpr hhi.le))]

def jetSquare (beta : ℝ) (vel : Coords 2) := vel 0 ^ 2 + (vel 1 / sin beta) ^ 2

def sourceEnergy (dim : ℕ) (test : ℝ × ℝ → ℝ) (point : ℝ × ℝ) :=
  sourceDensity dim point.1 point.2 * (jetSquare point.1 (jet test point) + test point ^ 2)

theorem mixed_kinetic {mat : SqMat 2} (hsym : mat.IsSymm) {beta upper : ℝ}
    (hpos : ∀ vel : Coords 2, 0 ≤ quadratic mat vel)
    (hupper : ∀ vel, quadratic mat vel ≤ upper * jetSquare beta vel) (first second : Coords 2) :
    |first ⬝ᵥ mat.mulVec second| ≤ upper * (jetSquare beta first + jetSquare beta second) := by
  have expand (left right : Coords 2) : quadratic mat (left + right) = quadratic mat left +
      2 * (left ⬝ᵥ mat.mulVec right) + quadratic mat right := by
    simp only [quadratic, mulVec_add, add_dotProduct, dotProduct_add]
    rw [hsym.dotProduct_mulVec_comm (x := right) (y := left)]
    ring
  have hp := hpos (first + second)
  have hm := hpos (first + -second)
  rw [expand] at hp hm
  simp only [quadratic, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at hm
  change 0 ≤ quadratic mat first + 2 * -(first ⬝ᵥ mat.mulVec second) + quadratic mat second at hm
  exact abs_le.mpr ⟨by linarith [hupper first, hupper second, hpos first, hpos second],
    by linarith [hupper first, hupper second, hpos first, hpos second]⟩

theorem pair_le_source {dim : ℕ} (dim_ge : 2 ≤ dim) {center : PhysicalCenter} (bounds : ChamberBounds dim center)
    (coeff offset : ℝ) : ∃ factor : ℝ, 0 ≤ factor ∧ ∀ first second point, interior point.1 point.2 →
    |pair dim center coeff offset first second point| ≤ factor * (sourceEnergy dim first point + sourceEnergy dim second point) := by
  obtain ⟨lower, upper, hl, hu, hbound⟩ := bounds.comparison
  let pot := |coeff| * 4393 + |offset|
  refine ⟨upper * (upper + pot), mul_nonneg hu.le (add_nonneg hu.le (by dsimp [pot]; positivity)), ?_⟩
  intro first second point hin
  let geom := geometry dim center point.1 point.2
  let den := sourceDensity dim point.1 point.2
  have hd : 0 ≤ den := mul_nonneg (radialWeight_bounds dim_ge hin.1).1 (angle_bounds hin.2).1
  obtain ⟨hlo, hhi, hmetric⟩ := hbound _ _ hin
  have hmass : 0 ≤ geom.density := le_trans (mul_nonneg hl.le hd) hlo
  have hk (vel : Coords 2) : 0 ≤ jetSquare point.1 vel := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hab := mixed_kinetic (PhysicalTrialPlaneAlgebra.inverseMetric_symm dim center point.1 point.2)
    (fun vel => (mul_nonneg hl.le (hk vel)).trans (hmetric vel).1) (fun vel => (hmetric vel).2)
    (jet first point) (jet second point)
  obtain ⟨hvlo, hvhi, _⟩ := bounds.curvature _ _ hin
  have hpotential : |geom.potential| ≤ 4393 := by
    rw [abs_of_nonneg (le_trans (by positivity) hvlo)]
    exact hvhi.trans (by split <;> norm_num)
  have hpot : |coeff * geom.potential + offset| ≤ pot := (abs_add_le _ _).trans (by
    rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hpotential (abs_nonneg _)) le_rfl)
  have hsquare : |first point| * |second point| ≤ first point ^ 2 + second point ^ 2 := by
    nlinarith [sq_nonneg (|first point| - |second point|), sq_abs (first point), sq_abs (second point),
      sq_nonneg (first point), sq_nonneg (second point)]
  let grad := jetSquare point.1 (jet first point) + jetSquare point.1 (jet second point)
  let mass := first point ^ 2 + second point ^ 2
  have hpot0 : 0 ≤ pot := by dsimp [pot]; positivity
  have hg0 : 0 ≤ grad := add_nonneg (hk _) (hk _)
  have hm0 : 0 ≤ mass := by dsimp [mass]; positivity
  have hterm : |(coeff * geom.potential + offset) * first point * second point| ≤ pot * mass := by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul hpot hsquare (by positivity) hpot0
  change |geom.density * (_ - _)| ≤ _
  rw [abs_mul, abs_of_nonneg hmass]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hab hterm)) hmass).trans
  have hmaj := mul_le_mul_of_nonneg_right hhi (add_nonneg (mul_nonneg hu.le hg0) (mul_nonneg hpot0 hm0))
  apply hmaj.trans
  have hslack := mul_nonneg (mul_nonneg hu.le hd) (add_nonneg (mul_nonneg hu.le hm0) (mul_nonneg hpot0 hg0))
  dsimp only [den, grad, mass, sourceEnergy] at hslack ⊢
  linarith only [hslack]

end Cartan.PhysicalTrialEnergyComparison
