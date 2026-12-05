import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Cartan.ChamberTrialCutoff

theorem transition_deriv_zero {value : ℝ} (outside : value ∉ Icc (0 : ℝ) 1) :
    deriv smoothTransition value = 0 := by
  rcases lt_or_ge value 0 with h | h
  · have heq : smoothTransition =ᶠ[𝓝 value] fun _ => 0 :=
      (gt_mem_nhds h).mono fun x hx => smoothTransition.zero_of_nonpos hx.le
    simpa using heq.deriv_eq
  · have h' : 1 < value := lt_of_not_ge fun hv => outside ⟨h, hv⟩
    have heq : smoothTransition =ᶠ[𝓝 value] fun _ => 1 :=
      (lt_mem_nhds h').mono fun x hx => smoothTransition.one_of_one_le hx.le
    simpa using heq.deriv_eq

theorem exists_transition_bound : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ value,
    |deriv smoothTransition value| ≤ bound := by
  obtain ⟨bound, _, hb⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) ((smoothTransition.contDiff (n := 1)).continuous_deriv_one.abs.continuousOn)
  let maximum := |deriv smoothTransition bound|
  refine ⟨maximum, abs_nonneg _, fun value => ?_⟩
  by_cases hv : value ∈ Icc (0 : ℝ) 1
  · exact hb hv
  · rw [transition_deriv_zero hv, abs_zero]; exact abs_nonneg _

def kernel (distance : ℝ) := (distance * (1 + log distance ^ 2))⁻¹

theorem kernel_integrable : IntegrableOn kernel (Ioi 0) := by
  unfold kernel
  simpa only [one_mul] using integrableOn_Ioi_zero_inv_mul_one_add_log_sq (b := 1) one_ne_zero

def width (index : ℕ) : ℝ := index + 1

theorem width_pos (index : ℕ) : 0 < width index := by unfold width; positivity

def wall (index : ℕ) (distance : ℝ) := if 0 < distance then
    smoothTransition (2 + log distance / width index) else 0

theorem wall_mem (index : ℕ) (distance : ℝ) : wall index distance ∈ Icc (0 : ℝ) 1 := by
  unfold wall
  split
  · exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem wall_zero {index : ℕ} {distance : ℝ} (h : distance ≤ exp (-2 * width index)) :
    wall index distance = 0 := by
  unfold wall
  split_ifs with hd
  · apply smoothTransition.zero_of_nonpos
    have hl := (log_le_iff_le_exp hd).2 h
    have hdiv : log distance / width index ≤ -2 := (div_le_iff₀ (width_pos _)).2 hl
    linarith
  · rfl

theorem wall_congr {distance : ℝ} (hd : 0 < distance) (index : ℕ) : wall index =ᶠ[𝓝 distance]
    fun arg => smoothTransition (2 + log arg / width index) :=
  (lt_mem_nhds hd).mono fun _ harg => if_pos harg

theorem wall_smooth (index : ℕ) : ContDiff ℝ ∞ (wall index) := by
  rw [contDiff_iff_contDiffAt]
  intro distance
  by_cases hd : 0 < distance
  · apply ContDiffAt.congr_of_eventuallyEq _ (wall_congr hd index)
    exact smoothTransition.contDiffAt.comp _
      (contDiffAt_const.add ((contDiffAt_log.mpr hd.ne').div_const _))
  · have hlt : distance < exp (-2 * width index) := (le_of_not_gt hd).trans_lt (exp_pos _)
    exact contDiffAt_const.congr_of_eventuallyEq ((gt_mem_nhds hlt).mono fun arg harg => wall_zero harg.le)

theorem wall_eventually_one {distance : ℝ} (hd : 0 < distance) :
    ∀ᶠ index : ℕ in atTop, wall index =ᶠ[𝓝 distance] fun _ => 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (-log distance)] with index hindex
  have hl : -width index < log distance := by unfold width; linarith
  have ha := (continuousAt_log hd.ne').eventually (lt_mem_nhds hl)
  filter_upwards [lt_mem_nhds hd, ha] with arg harg hlog
  rw [wall, if_pos harg]
  apply smoothTransition.one_of_one_le
  have : -1 < log arg / width index := (lt_div_iff₀ (width_pos _)).2 (by linarith)
  linarith

theorem wall_energy_bound {bound : ℝ} (hb : 0 ≤ bound)
    (hdiff : ∀ value, |deriv smoothTransition value| ≤ bound)
    (index : ℕ) {distance : ℝ} (hd : 0 < distance) :
    distance * deriv (wall index) distance ^ 2 ≤ 5 * bound ^ 2 * kernel distance := by
  let size := width index
  have hs : 0 < size := width_pos _
  have hs1 : 1 ≤ size := by dsimp [size, width]; linarith [Nat.cast_nonneg (α := ℝ) index]
  let arg := 2 + log distance / size
  have hder : deriv (wall index) distance = deriv smoothTransition arg * (distance⁻¹ / size) := by
    rw [(wall_congr hd index).deriv_eq]
    exact ((smoothTransition.contDiff.differentiable (n := 1) one_ne_zero).differentiableAt.hasDerivAt.comp
      distance (((Real.hasDerivAt_log hd.ne').div_const size).const_add 2)).deriv
  rw [hder]
  by_cases harg : arg ∈ Icc (0 : ℝ) 1
  · have hlower : -(2 * size) ≤ log distance := by
      have ha : -2 ≤ log distance / size := by linarith [(harg.1 : 0 ≤ 2 + log distance / size)]
      linarith [(le_div_iff₀ hs).1 ha]
    have hupper : log distance ≤ 2 * size := by
      have ha : log distance / size ≤ -1 := by linarith [(harg.2 : 2 + log distance / size ≤ 1)]
      linarith [(div_le_iff₀ hs).1 ha]
    have hsquare : log distance ^ 2 ≤ (2 * size) ^ 2 := sq_le_sq' hlower hupper
    have hweight : 1 + log distance ^ 2 ≤ 5 * size ^ 2 := by nlinarith [sq_nonneg (size - 1)]
    have hdiff' : deriv smoothTransition arg ^ 2 ≤ bound ^ 2 :=
      sq_le_sq' (abs_le.mp (hdiff arg)).1 (abs_le.mp (hdiff arg)).2
    have hpos : 0 < 1 + log distance ^ 2 := by positivity
    unfold kernel
    field_simp [hd.ne', hs.ne', hpos.ne']
    nlinarith only [mul_le_mul hdiff' hweight hpos.le (sq_nonneg bound), hd, hs,
      mul_le_mul_of_nonneg_right (mul_le_mul hdiff' hweight hpos.le (sq_nonneg bound)) hd.le]
  · rw [transition_deriv_zero harg]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    unfold kernel
    positivity

end Cartan.ChamberTrialCutoff
