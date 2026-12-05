import Cartan.Lib.AxialPolynomialSampling

noncomputable section

open Complex Metric Set
open scoped Real

namespace Cartan.AxialSampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem circle_inverse (radius angle : ℝ) :
    (circleMap 0 radius angle)⁻¹ = circleMap 0 radius⁻¹ (-angle) := by
  simp [circleMap, exp_neg, mul_comm]

private theorem circle_reverse (radius angle : ℝ) :
    circleMap 0 radius (2 * π - angle) = circleMap 0 radius (-angle) := by
  rw [show 2 * π - angle = -angle + 2 * π by ring]
  exact (periodic_circleMap 0 radius) (-angle)

omit [CompleteSpace E] in
private theorem inner_integral (f : ℂ → E) {radius : ℝ} (hr : 1 < radius)
    (symmetric : ∀ z, f z⁻¹ = f z) {w : ℂ} (hw : ‖w‖ = 1) :
    (∮ z in C(0, radius⁻¹), (z - w)⁻¹ • f z) =
      ∮ z in C(0, radius), (z⁻¹ - (z - w⁻¹)⁻¹) • f z := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hwi : ‖w⁻¹‖ = 1 := by simp [norm_inv, hw]
  let g (angle : ℝ) : E :=
    (circleMap 0 radius angle * I) •
      ((circleMap 0 radius angle)⁻¹ - (circleMap 0 radius angle - w⁻¹)⁻¹) •
        f (circleMap 0 radius angle)
  rw [circleIntegral, circleIntegral]
  simp only [deriv_circleMap]
  change _ = ∫ angle in 0..2 * π, g angle
  rw [← show (∫ angle in 0..2 * π, g (2 * π - angle)) = ∫ angle in 0..2 * π, g angle by
    simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
      (f := g) (a := 0) (b := 2 * π) (2 * π)]
  congr 1
  funext angle
  rw [show circleMap 0 radius⁻¹ angle = (circleMap 0 radius (-angle))⁻¹ by
    rw [circle_inverse, neg_neg]]
  simp only [g, circle_reverse, symmetric, smul_smul]
  let z := circleMap 0 radius (-angle)
  have hz : ‖z‖ = radius := by simp [z, abs_of_pos (zero_lt_one.trans hr)]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz; linarith
  have hzw : z - w⁻¹ ≠ 0 := by
    intro h
    have := congrArg norm (sub_eq_zero.mp h)
    rw [hz, hwi] at this
    linarith
  have hziw : z⁻¹ - w ≠ 0 := by
    intro h
    have := congrArg norm (sub_eq_zero.mp h)
    rw [norm_inv, hz, hw] at this
    have := inv_lt_one_of_one_lt₀ hr
    linarith
  congr 1
  change z⁻¹ * I * (z⁻¹ - w)⁻¹ = z * I * (z⁻¹ - (z - w⁻¹)⁻¹)
  have hone : z⁻¹ - w = -(w / z) * (z - w⁻¹) := by
    field_simp; ring
  rw [hone, mul_inv_rev, inv_neg, inv_div]
  field_simp
  ring_nf
  have hp : -1 + z * w ≠ 0 := by
    convert mul_ne_zero hzw hw0 using 1
    field_simp; ring
  field_simp [hp]; ring

theorem symmetric_annulus_cauchy (f : ℂ → E) {radius : ℝ} (hr : 1 < radius)
    (hd : ∀ z : ℂ, radius⁻¹ ≤ ‖z‖ → ‖z‖ ≤ radius → DifferentiableAt ℂ f z)
    (symmetric : ∀ z, f z⁻¹ = f z) {w : ℂ} (hw : ‖w‖ = 1) :
    f w = (2 * π * I : ℂ)⁻¹ •
      ((∮ z in C(0, radius), (z - w)⁻¹ • f z) +
       (∮ z in C(0, radius), (z - w⁻¹)⁻¹ • f z) -
       (∮ z in C(0, radius), z⁻¹ • f z)) := by
  have hpos : 0 < radius := zero_lt_one.trans hr
  have hsmall : radius⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hwball : w ∈ ball (0 : ℂ) radius := by simpa [mem_ball_zero_iff, hw] using hr
  have hwiball : w⁻¹ ∈ ball (0 : ℂ) radius := by
    simpa [mem_ball_zero_iff, norm_inv, hw] using hr
  let difference (z : ℂ) := f z - f w
  have hsym : ∀ z, difference z⁻¹ = difference z := fun z => by simp [difference, symmetric]
  have hcont : ContinuousOn (dslope f w) (closedBall (0 : ℂ) radius \ ball 0 radius⁻¹) := by
    intro z hz
    rcases eq_or_ne z w with rfl | hne
    · exact (continuousAt_dslope_same.mpr (hd z (by rw [hw]; exact hsmall.le)
        (by rw [hw]; exact hr.le))).continuousWithinAt
    · apply ContinuousAt.continuousWithinAt ((continuousAt_dslope_of_ne hne).2 ?_)
      exact (hd z (by simpa [mem_ball_zero_iff, not_lt] using hz.2)
        (by simpa [mem_closedBall_zero_iff] using hz.1)).continuousAt
  have hann := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (c := 0) (inv_pos.mpr hpos) (hsmall.le.trans hr.le) (countable_singleton w) hcont
    (fun z hz => (differentiableAt_dslope_of_ne (by simpa using hz.2)).2
      (hd z (le_of_lt (by simpa [mem_closedBall_zero_iff, not_le] using hz.1.2))
        (le_of_lt (by simpa [mem_ball_zero_iff] using hz.1.1))))
  have hds (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≠ 1) :
      (∮ z in C(0, r), dslope f w z) = ∮ z in C(0, r), (z - w)⁻¹ • difference z := by
    apply circleIntegral.integral_congr hr0
    intro z hz
    have hne : z ≠ w := by
      intro heq
      exact hr1 (by simpa [heq, hw, mem_sphere_iff_norm] using (mem_sphere_iff_norm.mp hz).symm)
    rw [dslope_of_ne _ hne, slope_def_module]
  rw [hds radius hpos.le (ne_of_gt hr), hds radius⁻¹ (inv_pos.mpr hpos).le (ne_of_lt hsmall),
    inner_integral difference hr hsym hw] at hann
  have hfcont : ContinuousOn f (sphere (0 : ℂ) radius) := by
    intro z hz
    simp only [mem_sphere_iff_norm, sub_zero] at hz
    exact (hd z (hz ▸ hsmall.le.trans hr.le) hz.le).continuousAt.continuousWithinAt
  have hfint : CircleIntegrable f 0 radius := hfcont.circleIntegrable hpos.le
  have hdint : CircleIntegrable difference 0 radius := hfint.sub (circleIntegrable_const _ _ _)
  have wz : (0 : ℂ) ∉ sphere (0 : ℂ) |radius| := by simp [abs_of_pos hpos, hpos.ne]
  have ww : w ∉ sphere (0 : ℂ) |radius| := by simpa [abs_of_pos hpos, mem_sphere_iff_norm, hw] using hr.ne
  have wwi : w⁻¹ ∉ sphere (0 : ℂ) |radius| := by
    simpa [abs_of_pos hpos, mem_sphere_iff_norm, hw, norm_inv] using hr.ne
  have integrate_kernel {g : ℂ → E} (hg : CircleIntegrable g 0 radius)
      {a : ℂ} (ha : a ∉ sphere (0 : ℂ) |radius|) :
      CircleIntegrable (fun z => (z - a)⁻¹ • g z) 0 radius := by
    simpa only [zpow_neg_one] using hg.sub_zpow_smul (-1) ha
  have integral_diff (a : ℂ) (ha : a ∈ ball (0 : ℂ) radius) (has : a ∉ sphere (0 : ℂ) |radius|) :
      (∮ z in C(0, radius), (z - a)⁻¹ • difference z) =
        (∮ z in C(0, radius), (z - a)⁻¹ • f z) - (2 * π * I : ℂ) • f w := by
    simp only [difference, smul_sub]
    rw [circleIntegral.integral_sub (integrate_kernel hfint has)
      (integrate_kernel (circleIntegrable_const (f w) 0 radius) has),
      circleIntegral.integral_smul_const, circleIntegral.integral_sub_inv_of_mem_ball ha]
  simp only [sub_smul] at hann
  rw [circleIntegral.integral_sub (by simpa using integrate_kernel hdint wz)
      (integrate_kernel hdint wwi), integral_diff w hwball ww,
    integral_diff w⁻¹ hwiball wwi] at hann
  rw [show (∮ z in C(0, radius), z⁻¹ • difference z) =
      (∮ z in C(0, radius), z⁻¹ • f z) - (2 * π * I : ℂ) • f w by
    simpa using integral_diff 0 (by simpa using hpos) wz] at hann
  have hscalar : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  apply (smul_right_injective E hscalar)
  simp only [smul_inv_smul₀ hscalar]
  calc
    _ = (∮ z in C(0, radius), (z - w)⁻¹ • f z) -
        ((∮ z in C(0, radius), (z - w)⁻¹ • f z) - (2 * π * I : ℂ) • f w) := by abel
    _ = _ := by rw [hann]; abel

end Cartan.AxialSampling
