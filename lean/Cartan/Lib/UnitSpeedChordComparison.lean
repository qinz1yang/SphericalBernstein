import Mathlib

noncomputable section

open Set Real
open scoped InnerProductSpace

namespace Cartan.UnitSpeedChordComparison

variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]

structure Arc (curve velocity accel : ℝ → Space) (length bound : ℝ) : Prop where
  position : ∀ time ∈ Icc 0 length, HasDerivAt curve (velocity time) time
  tangent : ∀ time ∈ Icc 0 length, HasDerivAt velocity (accel time) time
  unit : ∀ time ∈ Icc 0 length, ‖velocity time‖ = 1
  curvature : ∀ time ∈ Icc 0 length, ‖accel time‖ ≤ bound

variable {curve velocity accel : ℝ → Space} {length bound : ℝ}

private theorem projection_bound {axis tangent change : Space} (axisUnit : ‖axis‖ = 1)
    (tangentUnit : ‖tangent‖ = 1) (perp : ⟪tangent, change⟫_ℝ = 0) :
    |⟪axis, change⟫_ℝ| ≤ √(1 - ⟪axis, tangent⟫_ℝ ^ 2) * ‖change‖ := by
  let projected := axis - ⟪axis, tangent⟫_ℝ • tangent
  have sq : ‖projected‖ ^ 2 = 1 - ⟪axis, tangent⟫_ℝ ^ 2 := by
    simp only [projected, norm_sub_sq_real, axisUnit, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, tangentUnit, mul_one, one_pow, sq_abs]
    ring
  have pairing : ⟪projected, change⟫_ℝ = ⟪axis, change⟫_ℝ := by
    simp [projected, inner_sub_left, real_inner_smul_left, perp]
  rw [← sq, Real.sqrt_sq (norm_nonneg _), ← pairing]
  exact abs_real_inner_le_norm _ _

theorem angle_control (arc : Arc curve velocity accel length bound) {start finish : ℝ}
    (hstart : start ∈ Icc 0 length) (hfinish : finish ∈ Icc 0 length) :
    Real.arccos ⟪velocity start, velocity finish⟫_ℝ ≤ bound * |finish - start| := by
  have hlen : 0 ≤ length := hstart.1.trans hstart.2
  rcases hlen.eq_or_lt with zero | positive
  · have hs : start = 0 := by linarith [hstart.1, hstart.2]
    have hf : finish = 0 := by linarith [hfinish.1, hfinish.2]
    rw [hs, hf, real_inner_self_eq_norm_sq, arc.unit 0 (hs ▸ hstart)]
    simp
  let axis := velocity start
  have axisUnit : ‖axis‖ = 1 := arc.unit start hstart
  let component := fun time => ⟪axis, velocity time⟫_ℝ
  have compStart : component start = 1 := by simp [component, axis, arc.unit start hstart]
  have compBound (time : ℝ) (htime : time ∈ Icc 0 length) : |component time| ≤ 1 := by
    simpa [component, axisUnit, arc.unit time htime] using abs_real_inner_le_norm axis (velocity time)
  have compDer (time : ℝ) (htime : time ∈ Icc 0 length) :
      HasDerivAt component ⟪axis, accel time⟫_ℝ time := by
    simpa [component] using (hasDerivAt_const time axis).inner ℝ (arc.tangent time htime)
  have orth (time : ℝ) (htime : time ∈ Icc 0 length) : ⟪velocity time, accel time⟫_ℝ = 0 := by
    have unique := uniqueDiffOn_Icc positive time htime
    have hd := ((arc.tangent time htime).inner ℝ (arc.tangent time htime)).hasDerivWithinAt (s := Icc 0 length)
    have unitSq (arg : ℝ) (harg : arg ∈ Icc 0 length) : ⟪velocity arg, velocity arg⟫_ℝ = 1 := by
      simp [arc.unit arg harg]
    have hc : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) _ (Icc 0 length) time :=
      hd.congr (fun arg harg => (unitSq arg harg).symm) (unitSq time htime).symm
    have eq := hc.derivWithin unique
    rw [(hasDerivWithinAt_const time (Icc 0 length) (1 : ℝ)).derivWithin unique] at eq
    linarith [real_inner_comm (accel time) (velocity time)]
  let angles := fun scale : ℝ => |Real.arccos (scale * component finish) - Real.arccos (scale * component start)|
  have closed : IsClosed {scale | angles scale ≤ bound * |finish - start|} :=
    isClosed_le (show Continuous angles by dsimp [angles]; fun_prop) continuous_const
  have regular : Ioo (0 : ℝ) 1 ⊆ {scale | angles scale ≤ bound * |finish - start|} := by
    intro scale hscale
    have interior (time : ℝ) (htime : time ∈ Icc 0 length) : |scale * component time| < 1 := by
      rw [abs_mul, abs_of_pos hscale.1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (compBound time htime) hscale.1.le) (by linarith [hscale.2])
    let rate := fun time => -(1 / √(1 - (scale * component time) ^ 2)) * (scale * ⟪axis, accel time⟫_ℝ)
    have derivative (time : ℝ) (htime : time ∈ Icc 0 length) :
        HasDerivWithinAt (fun arg => Real.arccos (scale * component arg)) (rate time) (Icc 0 length) time := by
      obtain ⟨lower, upper⟩ := abs_lt.mp (interior time htime)
      exact ((Real.hasDerivAt_arccos lower.ne' upper.ne).comp time ((compDer time htime).const_mul scale)).hasDerivWithinAt
    have bounded (time : ℝ) (htime : time ∈ Icc 0 length) : ‖rate time‖ ≤ bound := by
      let value := component time
      have small := interior time htime
      change |scale * value| < 1 at small
      have scaleSq : scale ^ 2 ≤ 1 := by nlinarith [sq_lt_sq' (by linarith [hscale.1] : -1 < scale) hscale.2]
      have denominator : 0 < √(1 - (scale * value) ^ 2) := by
        apply Real.sqrt_pos.mpr
        nlinarith [sq_lt_sq' (abs_lt.mp small).1 (abs_lt.mp small).2]
      have comparison : √(1 - value ^ 2) ≤ √(1 - (scale * value) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_nonneg (sub_nonneg.mpr scaleSq) (sq_nonneg value)]
      have numer : |⟪axis, accel time⟫_ℝ| ≤ √(1 - value ^ 2) * ‖accel time‖ :=
        projection_bound axisUnit (arc.unit time htime) (orth time htime)
      change |-(1 / √(1 - (scale * value) ^ 2)) * (scale * ⟪axis, accel time⟫_ℝ)| ≤ bound
      rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr denominator), abs_mul, abs_of_pos hscale.1,
        one_div, ← div_eq_inv_mul, div_le_iff₀ denominator]
      calc
        scale * |⟪axis, accel time⟫_ℝ| ≤ 1 * |⟪axis, accel time⟫_ℝ| := by gcongr; exact hscale.2.le
        _ ≤ √(1 - value ^ 2) * ‖accel time‖ := by simpa using numer
        _ ≤ √(1 - (scale * value) ^ 2) * bound := by gcongr; exact arc.curvature time htime
        _ = _ := mul_comm ..
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le derivative bounded hstart hfinish
  have atOne : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by simp [closure_Ioo zero_ne_one]
  have result := closure_minimal regular closed atOne
  change |Real.arccos (1 * component finish) - Real.arccos (1 * component start)| ≤ _ at result
  simpa only [one_mul, compStart, Real.arccos_one, sub_zero, abs_of_nonneg (Real.arccos_nonneg _)] using result

private theorem compare_endpoints {lower upper lowerRate upperRate : ℝ → ℝ} (nonneg : 0 ≤ length)
    (hlo : ∀ time ∈ Icc 0 length, HasDerivAt lower (lowerRate time) time)
    (hhi : ∀ time ∈ Icc 0 length, HasDerivAt upper (upperRate time) time)
    (leRate : ∀ time ∈ Icc 0 length, lowerRate time ≤ upperRate time) :
    lower length - lower 0 ≤ upper length - upper 0 := by
  rcases nonneg.eq_or_lt with rfl | positive
  · simp
  have hd (time : ℝ) (htime : time ∈ Icc 0 length) := (hhi time htime).sub (hlo time htime)
  obtain ⟨time, htime, eq⟩ := exists_hasDerivAt_eq_slope (fun arg => upper arg - lower arg)
    (fun arg => upperRate arg - lowerRate arg) positive (fun arg inside => (hd arg inside).continuousAt.continuousWithinAt)
    (fun arg inside => hd arg (Ioo_subset_Icc_self inside))
  have hn := div_nonneg_iff.mp (eq ▸ sub_nonneg.mpr (leRate time (Ioo_subset_Icc_self htime)))
  rcases hn with hn | hn <;> linarith [hn.1, hn.2]

theorem chord_lower (arc : Arc curve velocity accel length bound) (nonneg : 0 ≤ length) (positive : 0 < bound)
    (short : length ≤ Real.pi / bound) :
    2 * Real.sin (bound * length / 2) / bound ≤ ‖curve length - curve 0‖ := by
  let mid := length / 2
  have hm : mid ∈ Icc 0 length := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let axis := velocity mid
  have component (time : ℝ) (htime : time ∈ Icc 0 length) :
      Real.cos (bound * (time - mid)) ≤ ⟪axis, velocity time⟫_ℝ := by
    have pairBound := abs_real_inner_le_norm axis (velocity time)
    rw [show ‖axis‖ = 1 from arc.unit mid hm, arc.unit time htime, one_mul] at pairBound
    rw [← Real.cos_arccos (abs_le.mp pairBound).1 (abs_le.mp pairBound).2, ← Real.cos_abs,
      abs_mul, abs_of_pos positive]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _ ) _ (angle_control arc hm htime)
    have width : |time - mid| ≤ length := abs_le.mpr ⟨by linarith [htime.1, hm.2], by linarith [htime.2, hm.1]⟩
    calc
      bound * |time - mid| ≤ bound * length := by gcongr
      _ ≤ Real.pi := by linarith [(le_div_iff₀ positive).mp short]
  let lower := fun time => Real.sin (bound * (time - mid)) / bound
  have hlo (time : ℝ) : HasDerivAt lower (Real.cos (bound * (time - mid))) time := by
    simpa [lower, positive.ne'] using (((((hasDerivAt_id time).sub_const mid).const_mul bound).sin).div_const bound)
  have hhi (time : ℝ) (htime : time ∈ Icc 0 length) :
      HasDerivAt (fun arg => ⟪axis, curve arg⟫_ℝ) ⟪axis, velocity time⟫_ℝ time := by
    simpa using (hasDerivAt_const time axis).inner ℝ (arc.position time htime)
  have comparison := compare_endpoints nonneg (fun time _ => hlo time) hhi component
  change Real.sin (bound * (length - mid)) / bound - Real.sin (bound * (0 - mid)) / bound ≤ _ at comparison
  rw [show bound * (length - mid) = bound * length / 2 by dsimp [mid]; ring,
      show bound * (0 - mid) = -(bound * length / 2) by dsimp [mid]; ring, Real.sin_neg,
      ← inner_sub_right] at comparison
  have upper := real_inner_le_norm axis (curve length - curve 0)
  rw [show ‖axis‖ = 1 from arc.unit mid hm, one_mul] at upper
  calc
    _ = Real.sin (bound * length / 2) / bound - -Real.sin (bound * length / 2) / bound := by ring
    _ ≤ _ := comparison.trans upper

theorem normal_displacement (arc : Arc curve velocity accel length bound) (nonneg : 0 ≤ length)
    {normal : Space} (hn : ‖normal‖ ≤ 1) (perp : ⟪normal, velocity 0⟫_ℝ = 0) :
    2 * |⟪normal, curve length - curve 0⟫_ℝ| ≤ bound * length ^ 2 := by
  have upper (axis : Space) (unit : ‖axis‖ ≤ 1) (orth : ⟪axis, velocity 0⟫_ℝ = 0) :
      ⟪axis, curve length - curve 0⟫_ℝ ≤ bound * length ^ 2 / 2 := by
    have hvel (time : ℝ) (htime : time ∈ Icc 0 length) : ‖velocity time - velocity 0‖ ≤ bound * time := by
      simpa [Real.norm_eq_abs, abs_of_nonneg htime.1] using
        (convex_Icc (0 : ℝ) length).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun arg inside => (arc.tangent arg inside).hasDerivWithinAt) arc.curvature (left_mem_Icc.mpr nonneg) htime
    have hb (time : ℝ) (htime : time ∈ Icc 0 length) : ⟪axis, velocity time⟫_ℝ ≤ bound * time := by
      calc
        ⟪axis, velocity time⟫_ℝ = ⟪axis, velocity time - velocity 0⟫_ℝ := by rw [inner_sub_right, orth, sub_zero]
        _ ≤ ‖axis‖ * ‖velocity time - velocity 0‖ := real_inner_le_norm ..
        _ ≤ 1 * ‖velocity time - velocity 0‖ := by gcongr
        _ ≤ _ := by simpa using hvel time htime
    have hlo (time : ℝ) (htime : time ∈ Icc 0 length) :
        HasDerivAt (fun arg => ⟪axis, curve arg⟫_ℝ) ⟪axis, velocity time⟫_ℝ time := by
      simpa using (hasDerivAt_const time axis).inner ℝ (arc.position time htime)
    have hhi (time : ℝ) : HasDerivAt (fun arg : ℝ => bound * arg ^ 2 / 2) (bound * time) time := by
      convert! ((((hasDerivAt_id time).pow 2).const_mul bound).div_const 2) using 1
      simp
      ring
    simpa [inner_sub_right] using compare_endpoints nonneg hlo (fun time _ => hhi time) hb
  have both := upper (-normal) (by simpa using hn) (by simp [perp])
  rw [inner_neg_left] at both
  have habs := abs_le.mpr ⟨by linarith only [both], upper normal hn perp⟩
  linarith only [habs]

theorem support (arc : Arc curve velocity accel length bound) (nonneg : 0 ≤ length) (positive : 0 < bound)
    (short : length ≤ Real.pi / bound) {normal : Space} (hn : ‖normal‖ ≤ 1) (perp : ⟪normal, velocity 0⟫_ℝ = 0)
    {constant : ℝ} (slack : bound * Real.pi ^ 2 < 4 * constant) (distinct : curve length - curve 0 ≠ 0) :
    2 * |⟪normal, curve length - curve 0⟫_ℝ| < constant * ‖curve length - curve 0‖ ^ 2 := by
  let chord := curve length - curve 0
  have chordPos : 0 < ‖chord‖ := norm_pos_iff.mpr distinct
  have lower := chord_lower arc nonneg positive short
  have cutoff : bound * length / 2 ≤ Real.pi / 2 := by linarith [(le_div_iff₀ positive).mp short]
  have half := Real.mul_le_sin (show 0 ≤ bound * length / 2 by positivity) cutoff
  have lengthLe : 2 * length ≤ Real.pi * ‖chord‖ := by
    have hl := (div_le_iff₀ positive).mp lower
    have hh : (2 / Real.pi) * (bound * length / 2) = bound * length / Real.pi := by ring
    rw [hh] at half
    have hi := mul_le_mul_of_nonneg_right hl Real.pi_pos.le
    exact le_of_mul_le_mul_left (a := bound) (b := 2 * length) (c := Real.pi * ‖chord‖)
      (by dsimp [chord]; nlinarith only [(div_le_iff₀ Real.pi_pos).mp half, hi]) positive
  have hs := (sq_le_sq₀ (by positivity) (mul_nonneg Real.pi_pos.le chordPos.le)).mpr lengthLe
  calc
    _ ≤ bound * length ^ 2 := normal_displacement arc nonneg hn perp
    _ < constant * ‖chord‖ ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hs positive.le, mul_lt_mul_of_pos_right slack (sq_pos_of_pos chordPos)]

theorem cutoff_chord (arc : Arc curve velocity accel (Real.pi / bound) bound) (positive : 0 < bound) :
    2 / bound ≤ ‖curve (Real.pi / bound) - curve 0‖ := by
  have estimate := chord_lower arc (div_nonneg Real.pi_pos.le positive.le) positive le_rfl
  simpa [mul_div_cancel₀ _ positive.ne'] using estimate

end Cartan.UnitSpeedChordComparison
