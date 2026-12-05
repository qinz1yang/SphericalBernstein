import Cartan.Lib.AngularContactMetric

noncomputable section

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ}

theorem diagonal_difference (B : LinearMap.BilinForm ℝ (Point size)) (K : ℝ)
    (hB : ∀ u v, |B u v| ≤ K * length u * length v) (n m : Point size) :
    |B n n - B m m| ≤ K * (length (n-m) * length (n+m)) := by
  have h : B (n-m) (n+m) + B (n+m) (n-m) = 2 * (B n n - B m m) := by
    simp [map_sub, map_add] <;> ring
  have hab := abs_add_le (B (n-m) (n+m)) (B (n+m) (n-m))
  rw [h, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hab
  linarith only [hab, hB (n-m) (n+m), hB (n+m) (n-m)]

theorem normal_product (A n : Point size) (hn : pairing n n = 1) (hQ : 0 < length A) :
    length A * (length (n - (length A)⁻¹ • A) * length (n + (length A)⁻¹ • A)) =
      2 * length (A - pairing A n • n) := by
  let m := (length A)⁻¹ • A
  have hm : pairing m m = 1 := by
    dsimp only [m]
    rw [pair_smul_left, pair_smul_right, ← len_sq]; field_simp
  have hc : length A * pairing n m = pairing A n := by
    dsimp only [m]
    rw [pair_smul_right, pair_comm n A]; field_simp
  have hminus : length (n-m)^2 = 2 - 2*pairing n m := by
    simp only [len_sq, pair_sub_left, pair_sub_right, hm, hn, pair_comm m n]; ring
  have hplus : length (n+m)^2 = 2 + 2*pairing n m := by
    simp only [len_sq, pair_add_left, pair_add_right, hm, hn, pair_comm m n]; ring
  change length A * (length (n-m) * length (n+m)) = _
  apply (sq_eq_sq₀ (mul_nonneg hQ.le (mul_nonneg (len_nonneg _) (len_nonneg _)))
    (mul_nonneg (by norm_num) (len_nonneg _))).mp
  rw [mul_pow, mul_pow, hminus, hplus]
  calc
    _ = 4*(length A^2 - (length A * pairing n m)^2) := by ring
    _ = _ := by rw [hc, mul_pow, residual_sq A n hn]; ring

theorem distance_normal_difference (B : LinearMap.BilinForm ℝ (Point size)) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ u v, |B u v| ≤ K * length u * length v) (A n : Point size)
    (hn : pairing n n = 1) (hQ : 1 ≤ length A) :
    |B n n - B ((length A)⁻¹ • A) ((length A)⁻¹ • A)| ≤ 2*K*length (A - pairing A n • n) := by
  let m := (length A)⁻¹ • A
  have h := diagonal_difference B K hB n m
  have hprod := normal_product A n hn (by linarith)
  change length A * (length (n-m) * length (n+m)) = _ at hprod
  have hs := le_mul_of_one_le_left (mul_nonneg (len_nonneg (n-m)) (len_nonneg (n+m))) hQ
  rw [hprod] at hs
  exact h.trans ((mul_le_mul_of_nonneg_left hs hK).trans_eq (by ring))

theorem time_lower (A n : Point size) (hn : pairing n n = 1) (ha : ‖A.2‖ = 1)
    (speed : ℝ) (hs : 1 ≤ speed) (hA : length A ≤ speed)
    (hp : length (A - pairing A n • n) ≤ 1/16) :
    (15/16:ℝ)^2 / speed^2 ≤ ‖n.2‖^2 := by
  let p := A - pairing A n • n
  have heq : p.2 + pairing A n • n.2 = A.2 := by simp [p]
  have h : 1 ≤ length p + speed * ‖n.2‖ := calc
    1 = ‖p.2 + pairing A n • n.2‖ := by rw [heq,ha]
    _ ≤ ‖p.2‖ + ‖pairing A n • n.2‖ := norm_add_le _ _
    _ ≤ length p + speed * ‖n.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (snd_le_len _) (mul_le_mul_of_nonneg_right ((pair_unit_le A n hn).trans hA) (norm_nonneg _))
  change length p ≤ _ at hp
  have hs' : 0 < speed := by linarith
  have hdiv : (15/16:ℝ)/speed ≤ ‖n.2‖ := (div_le_iff₀ hs').mpr (by linarith)
  simpa only [div_pow] using (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hdiv

theorem contact_slope (x A : Point size) (g : Point size → ℝ) (sign r : ℝ)
    (hs : |sign| = 1) (hn : pairing (unitNormal g x) (unitNormal g x) = 1)
    (hc : levelProjection g x (sign • A + r • timeAxis size) = 0) :
    length (levelProjection g x A) ≤ |r| := by
  rw [← proj_apply, map_add, map_smul, map_smul] at hc
  have h : sign • projMap x g A = (-r) • projMap x g (timeAxis size) := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hc
  have hl := congrArg length h
  simp only [len_smul, hs, one_mul, abs_neg, proj_apply] at hl
  rw [hl]
  exact mul_le_of_le_one_right (abs_nonneg _) (proj_time_len x g hn)

end Cartan.AngularCylinder.Contact
