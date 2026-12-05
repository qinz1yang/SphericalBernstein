import Cartan.Lib.RelativeSixJetApproximation

namespace Cartan.PowerHingeSmoothing

open Set Filter
open scoped ContDiff Topology
open RelativeSixJetApproximation

noncomputable section

def hinge (x : ℝ) : ℝ := if 0 ≤ x then x ^ 13 else 0

private def profile (x : ℝ) : ℝ := Real.smoothTransition x * x ^ 13

private theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.mul (contDiff_id.pow 13)

theorem hinge_regular : ContDiff ℝ 6 hinge := by
  have he : hinge = fun x : ℝ => (x ^ 13 + (x ^ 2) ^ (13 / 2 : ℝ)) / 2 := by
    funext x
    have hp : (x ^ 2) ^ (13 / 2 : ℝ) = |x| ^ 13 := by
      rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    rw [hp]
    rcases le_or_gt 0 x with hx | hx
    · simp [hinge, hx, abs_of_nonneg hx]
    · simp [hinge, hx.not_ge, abs_of_neg hx]
      ring
  rw [he]
  exact ((contDiff_id.pow 13).add ((Real.contDiff_rpow_const_of_le
    (n := 6) (p := 13 / 2) (by norm_num)).comp (contDiff_id.pow 2))).div_const 2

private def errorProfile : ℝ → ℝ := profile - hinge

private theorem error_regular : ContDiff ℝ 6 errorProfile :=
  (profile_smooth.of_le (by simp)).sub hinge_regular

private theorem error_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) : errorProfile x = 0 := by
  rcases hx with h | h
  · rcases h.lt_or_eq with hn | rfl
    · simp [errorProfile, profile, hinge, Real.smoothTransition.zero_of_nonpos h, hn.not_ge]
    · simp [errorProfile, profile, hinge]
  · simp [errorProfile, profile, hinge, Real.smoothTransition.one_of_one_le h, zero_le_one.trans h]

private theorem jet_bound : ∃ bound : ℝ, 0 < bound ∧ ∀ order : ℕ, order ≤ 6 → ∀ x : ℝ,
    |iteratedDeriv order errorProfile x| ≤ bound := by
  have each (order : Fin 7) : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ x : ℝ,
      |iteratedDeriv (order : ℕ) errorProfile x| ≤ bound := by
    have ho : (order.val : WithTop ℕ∞) ≤ 6 := by exact_mod_cast (show order.val ≤ 6 by omega)
    obtain ⟨bound, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := iteratedDeriv order.val errorProfile)
      (error_regular.continuous_iteratedDeriv order.val ho).continuousOn
    refine ⟨max 0 bound, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hb x hx).trans (le_max_right _ _)
    · have he : errorProfile =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
        by_cases hl : x < 0
        · filter_upwards [gt_mem_nhds hl] with y hy using error_zero (Or.inl hy.le)
        · have hr : 1 < x := by by_contra! h; exact hx ⟨le_of_not_gt hl, h⟩
          filter_upwards [lt_mem_nhds hr] with y hy using error_zero (Or.inr hy.le)
      rw [(he.iteratedDeriv _).eq_of_nhds, iteratedDeriv_const_zero, abs_zero]
      exact le_max_left _ _
  choose bounds hbound hj using each
  refine ⟨(∑ index, bounds index) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => hbound k) zero_lt_one, fun order ho x => ?_⟩
  let index : Fin 7 := ⟨order, by omega⟩
  have hs : bounds index ≤ ∑ k, bounds k := Finset.single_le_sum (fun k _ => hbound k) (Finset.mem_univ index)
  exact (hj index x).trans (by linarith)

private theorem scaled_hinge {width : ℝ} (hw : 0 < width) (x : ℝ) :
    width ^ 13 * hinge (width⁻¹ * x) = hinge x := by
  by_cases hx : 0 ≤ x
  · simp only [hinge, ite_eq_left hx, ite_eq_left (mul_nonneg (inv_pos.mpr hw).le hx), ← mul_pow]
    congr 1
    field_simp
  · simp [hinge, hx, (mul_neg_of_pos_of_neg (inv_pos.mpr hw) (lt_of_not_ge hx)).not_ge]

theorem approximable {left right pivot : ℝ} (hl : left < pivot) (hr : pivot < right) :
    Approximable left right (fun x => hinge (x - pivot)) := by
  have base : ContDiff ℝ 6 (fun x : ℝ => hinge (x - pivot)) :=
    hinge_regular.comp (contDiff_id.sub contDiff_const)
  refine ⟨base, fun tolerance ht => ?_⟩
  obtain ⟨bound, hb, hj⟩ := jet_bound
  let width := min (min 1 (right - pivot)) (tolerance / (2 * bound))
  have hw : 0 < width := lt_min (lt_min zero_lt_one (sub_pos.mpr hr)) (div_pos ht (by positivity))
  have small : width ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have room : width ≤ right - pivot := (min_le_left _ _).trans (min_le_right _ _)
  have tight : width * bound < tolerance := by
    have h := (le_div_iff₀ (show 0 < 2 * bound by positivity)).mp
      (min_le_right (min 1 (right - pivot)) (tolerance / (2 * bound)))
    dsimp [width]
    linarith
  let smooth := fun x : ℝ => width ^ 13 * profile (width⁻¹ * (x - pivot))
  have hs : ContDiff ℝ ∞ smooth := contDiff_const.mul
    (profile_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have err (x : ℝ) : smooth x - hinge (x - pivot) = width ^ 13 * errorProfile (width⁻¹ * (x - pivot)) := by
    dsimp [smooth, errorProfile]
    rw [mul_sub (width ^ 13), scaled_hinge hw]
  refine ⟨smooth, hs, fun x hx => sub_eq_zero.mp ?_, fun order ho x => ?_⟩
  · rw [err, error_zero, mul_zero]
    rcases hx with hx | hx
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hw).le (by linarith))
    · right
      rw [← div_eq_inv_mul, le_div_iff₀ hw]
      linarith
  · have horder : (order : WithTop ℕ∞) ≤ 6 := by exact_mod_cast ho
    rw [← iteratedDeriv_fun_sub (hs.of_le (by simp)).contDiffAt (base.of_le horder).contDiffAt,
      funext err, iteratedDeriv_const_mul_field]
    change |width ^ 13 * iteratedDeriv order (fun z => (fun y => errorProfile (width⁻¹ * y)) (z - pivot)) x| < _
    rw [iteratedDeriv_comp_sub_const (f := fun y : ℝ => errorProfile (width⁻¹ * y)) (s := pivot),
      iteratedDeriv_comp_const_mul (error_regular.of_le horder)]
    have fac : width ^ 13 * (width⁻¹) ^ order = width ^ (13 - order) := by
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hw.ne'), ← pow_add]
      congr 1
      omega
    rw [← mul_assoc, fac, abs_mul, abs_of_nonneg (pow_nonneg hw.le _)]
    have hp : width ^ (13 - order) ≤ width := by
      simpa using pow_le_pow_of_le_one hw.le small (show 1 ≤ 13 - order by omega)
    exact (mul_le_mul hp (hj order ho _) (abs_nonneg _) hw.le).trans_lt tight

end

end Cartan.PowerHingeSmoothing
