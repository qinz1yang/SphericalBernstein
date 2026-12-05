import Cartan.Defs

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.ShortMeridianProjection

private theorem projection_lower {curve : ℝ → Vec 3} {lo hi bound : ℝ} (ordered : lo ≤ hi)
    (hd : ∀ z ∈ Icc lo hi, DifferentiableAt ℝ curve z) (axis : Vec 3)
    (hbound : ∀ z ∈ Icc lo hi, bound ≤ ⟪axis, deriv curve z⟫_ℝ) :
    bound * (hi - lo) ≤ ⟪axis, curve hi - curve lo⟫_ℝ := by
  rcases ordered.eq_or_lt with rfl | hlt
  · simp
  have hh (z : ℝ) (hz : z ∈ Icc lo hi) :
      HasDerivAt (fun arg => ⟪axis, curve arg⟫_ℝ) ⟪axis, deriv curve z⟫_ℝ z := by
    simpa using (hasDerivAt_const z axis).inner ℝ (hd z hz).hasDerivAt
  obtain ⟨z, hz, hval⟩ := exists_hasDerivAt_eq_slope (fun arg => ⟪axis, curve arg⟫_ℝ)
    (fun arg => ⟪axis, deriv curve arg⟫_ℝ) hlt
    (fun arg harg => (hh arg harg).continuousAt.continuousWithinAt)
    (fun arg harg => hh arg (Ioo_subset_Icc_self harg))
  rw [inner_sub_right]
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((hbound z (Ioo_subset_Icc_self hz)).trans_eq hval)

theorem ordered_short_chord {curve : ℝ → Vec 3} {lo hi foot : ℝ} (hfoot : foot ∈ Icc lo hi)
    (hwidth : hi - lo ≤ 1 / 64) (normal : Vec 3) (hn : ‖normal‖ ≤ 1)
    (hd : ∀ z ∈ Icc lo hi, DifferentiableAt ℝ curve z)
    (hspeed : ∀ z ∈ Icc lo hi, 1 / 12 ≤ ‖deriv curve z‖)
    (horth : ⟪normal, direction (deriv curve foot)⟫_ℝ = 0)
    (hlip : ∀ z ∈ Icc lo hi, ‖direction (deriv curve z) - direction (deriv curve foot)‖ ≤
      48 * |z - foot|) :
    2 * |⟪normal, curve hi - curve lo⟫_ℝ| ≤ 2560 * ‖curve hi - curve lo‖ ^ 2 := by
  let tangent := fun z => direction (deriv curve z)
  let initial := tangent foot
  let width := hi - lo
  let chord := curve hi - curve lo
  have ordered := hfoot.1.trans hfoot.2
  have hwidth0 : 0 ≤ width := sub_nonneg.mpr ordered
  have hunit (z : ℝ) (hz : z ∈ Icc lo hi) : ‖tangent z‖ = 1 :=
    NormedSpace.norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp (by linarith [hspeed z hz]))
  have hinit : ‖initial‖ = 1 := hunit foot hfoot
  have hprojections (z : ℝ) (hz : z ∈ Icc lo hi) :
      7 / 10 * ‖deriv curve z‖ ≤ ⟪initial, deriv curve z⟫_ℝ ∧
      |⟪normal, deriv curve z⟫_ℝ| ≤ 48 * width * ‖deriv curve z‖ := by
    have hoff : |z - foot| ≤ width := by
      apply abs_le.mpr
      dsimp [width]
      constructor <;> linarith [hfoot.1, hfoot.2, hz.1, hz.2]
    have hclose : ‖tangent z - initial‖ ≤ 48 * width :=
      (hlip z hz).trans (by gcongr)
    have hsmall : ‖tangent z - initial‖ ≤ 3 / 4 := by linarith only [hclose, hwidth]
    have hsq := norm_sub_sq_real (tangent z) initial
    rw [hunit z hz, hinit, real_inner_comm] at hsq
    have hangle : 7 / 10 ≤ ⟪initial, tangent z⟫_ℝ := by
      nlinarith only [hsq, sq_le_sq₀ (norm_nonneg (tangent z - initial)) (by norm_num : (0 : ℝ) ≤ 3 / 4) |>.mpr hsmall]
    have hnormal : |⟪normal, tangent z⟫_ℝ| ≤ 48 * width := calc
      _ = |⟪normal, tangent z - initial⟫_ℝ| := by rw [inner_sub_right, horth, sub_zero]
      _ ≤ ‖normal‖ * ‖tangent z - initial‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖tangent z - initial‖ := by gcongr
      _ ≤ _ := by simpa only [one_mul] using hclose
    have hvel : ‖deriv curve z‖ • tangent z = deriv curve z := NormedSpace.norm_smul_normalize _
    have he (axis : Vec 3) : ⟪axis, deriv curve z⟫_ℝ = ‖deriv curve z‖ * ⟪axis, tangent z⟫_ℝ := by
      conv_lhs => rw [← hvel]
      rw [real_inner_smul_right]
    rw [he initial, he normal, abs_mul, abs_of_nonneg (norm_nonneg _)]
    constructor <;> nlinarith [mul_nonneg (norm_nonneg (deriv curve z)) (sub_nonneg.mpr hangle),
      mul_nonneg (norm_nonneg (deriv curve z)) (sub_nonneg.mpr hnormal)]
  have hlow : 1 / 18 * width ≤ ⟪initial, chord⟫_ℝ := by
    apply projection_lower ordered hd
    intro z hz
    linarith [(hprojections z hz).1, hspeed z hz]
  have hrad (z : ℝ) (hz : z ∈ Icc lo hi) :
      |⟪normal, deriv curve z⟫_ℝ| ≤ 70 * width * ⟪initial, deriv curve z⟫_ℝ := by
    obtain ⟨hfirst, hsecond⟩ := hprojections z hz
    nlinarith [mul_le_mul_of_nonneg_left hfirst hwidth0,
      mul_nonneg hwidth0 (norm_nonneg (deriv curve z))]
  have hplus : 0 ≤ ⟪(70 * width) • initial + normal, chord⟫_ℝ := by
    refine (zero_mul width).symm.le.trans (projection_lower ordered hd _ ?_)
    intro z hz
    rw [inner_add_left, real_inner_smul_left]
    linarith [(abs_le.mp (hrad z hz)).1]
  have hminus : 0 ≤ ⟪(70 * width) • initial - normal, chord⟫_ℝ := by
    refine (zero_mul width).symm.le.trans (projection_lower ordered hd _ ?_)
    intro z hz
    rw [inner_sub_left, real_inner_smul_left]
    linarith [(abs_le.mp (hrad z hz)).2]
  rw [inner_add_left, real_inner_smul_left] at hplus
  rw [inner_sub_left, real_inner_smul_left] at hminus
  have hcomp : |⟪normal, chord⟫_ℝ| ≤ 70 * width * ⟪initial, chord⟫_ℝ := abs_le.mpr (by constructor <;> linarith)
  have hch : ⟪initial, chord⟫_ℝ ≤ ‖chord‖ := by simpa [hinit] using real_inner_le_norm initial chord
  have hsep : width ≤ 18 * ‖chord‖ := by linarith
  change 2 * |⟪normal, chord⟫_ℝ| ≤ 2560 * ‖chord‖ ^ 2
  calc
    _ ≤ 2 * (70 * width * ‖chord‖) := by gcongr; exact hcomp.trans (by gcongr)
    _ ≤ 2 * (70 * (18 * ‖chord‖) * ‖chord‖) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg ‖chord‖]

end Cartan.ShortMeridianProjection
