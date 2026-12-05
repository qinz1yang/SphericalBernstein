import Cartan.Lib.FoldedCoreSlabModel

noncomputable section

open Set

namespace Cartan.FoldedCoreSlabAdjacentSlices

open AngularCylinder FoldedCoreSlab FoldedSharpStripEstimates SharpContinuation

theorem adjacent {good : Set ℝ} (closed : IsClosed good) {lower upper width : ℝ}
    (wide : 2 * width ≤ upper - lower)
    (bracket : ∀ time ∈ Icc lower upper, ∃ left ∈ Icc (time - width) time ∩ good,
      ∃ right ∈ Icc time (time + width) ∩ good, True) {time : ℝ} (core : time ∈ Icc lower upper) :
    ∃ left ∈ Icc (time - width) time ∩ good, ∃ right ∈ Icc time (time + width) ∩ good,
      right - left ≤ width := by
  obtain ⟨first, firstAt, last, lastAt, _⟩ := bracket time core
  obtain ⟨left, leftAt, greatest⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest ⟨first, firstAt⟩
  obtain ⟨right, rightAt, least⟩ := (isCompact_Icc.inter_right closed).exists_isLeast ⟨last, lastAt⟩
  refine ⟨left, leftAt, right, rightAt, ?_⟩
  have gap {slice : ℝ} (bounded : slice ∈ good) (after : left < slice) (before : slice < right) : False := by
    rcases le_total slice time with early | late
    · exact (not_le.mpr after) (greatest ⟨⟨leftAt.1.1.trans after.le, early⟩, bounded⟩)
    · exact (not_le.mpr before) (least ⟨⟨late, before.le.trans rightAt.1.2⟩, bounded⟩)
  by_contra! far
  by_cases rightCore : right ≤ upper
  · let probe := (left + width + right) / 2
    have near : probe ∈ Icc lower upper := by
      dsimp [probe]; constructor <;> linarith [core.1, leftAt.1.1]
    obtain ⟨slice, within, _⟩ := bracket probe near
    exact gap within.2 (by dsimp [probe] at within; linarith [within.1.1])
      (by dsimp [probe] at within; linarith [within.1.2])
  · have leftCore : lower ≤ left := by linarith [leftAt.1.1, rightAt.1.2]
    let probe := (left + right - width) / 2
    have near : probe ∈ Icc lower upper := by
      dsimp [probe]; constructor <;> linarith [core.2, rightAt.1.2]
    obtain ⟨_, _, slice, within, _⟩ := bracket probe near
    exact gap within.2 (by dsimp [probe] at within; linarith [within.1.1])
      (by dsimp [probe] at within; linarith [within.1.2])

theorem core_width {param : ℝ} (positive : 0 < param) (upper : param ≤ 1) :
    2 * (1 / 128 : ℝ) ≤ stripTime param 11 - stripTime param (3 / 8) := by
  have derivative (radius : ℝ) (member : radius ∈ Icc (3 / 8 : ℝ) 11) :=
    hasDerivAt_stripTime positive.le (lt_of_lt_of_le (by norm_num) member.1)
  obtain ⟨mid, inside, slope⟩ := exists_hasDerivAt_eq_slope (stripTime param)
    (fun radius => 1 / Real.sqrt (radius ^ 2 + param)) (by norm_num : (3 / 8 : ℝ) < 11)
    (fun radius member => (derivative radius member).continuousAt.continuousWithinAt)
    (fun radius member => derivative radius (Ioo_subset_Icc_self member))
  have root : Real.sqrt (mid ^ 2 + param) ≤ 12 := (Real.sqrt_le_left (by norm_num)).mpr (by
    nlinarith only [upper, sq_le_sq' (by linarith [inside.1] : -(11 : ℝ) ≤ mid) inside.2.le])
  have lower := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (show 0 < mid ^ 2 + param by positivity)) root
  rw [slope] at lower
  linarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 11 - 3 / 8)).mp lower]

def logRadius (param time : ℝ) := Real.log (max (1 / 3) (radialVariable param time))

theorem logRadius_continuous {param : ℝ} (positive : 0 < param) : Continuous (logRadius param) := by
  unfold logRadius radialVariable
  simp only [ite_eq_right positive.ne']
  exact (continuous_const.max (continuous_const.mul Real.continuous_sinh)).log fun clock =>
    ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 3).trans_le (le_max_left ..))

theorem radius_time {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    radialVariable param (timeAt param logq) = Real.exp logq := by
  simp only [radialVariable, timeAt, stripTime, ite_eq_right positive.ne', Real.sinh_arsinh]
  field_simp [(Real.sqrt_pos.mpr positive).ne']

theorem clock_log {param time : ℝ} (positive : 0 < param) (buffer : time ∈ timeStrip param (1 / 3) 12) :
    timeAt param (logRadius param time) = time := by
  have large : 1 / 3 ≤ radialVariable param time := buffer.1
  have nonzero : 0 < radialVariable param time := lt_of_lt_of_le (by norm_num) large
  rw [timeAt, logRadius, max_eq_right large, Real.exp_log nonzero]
  simp only [stripTime, radialVariable, ite_eq_right positive.ne',
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr positive).ne', Real.arsinh_sinh]

theorem tight_slices {param boundary : ℝ} (positive : 0 < param) (upper : param ≤ 1)
    {height : Field ℝ} (continuous : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    (slices : BracketingHeightSlices param height boundary) {time : ℝ} (core : time ∈ timeStrip param (3 / 8) 11) :
    ∃ left ∈ Icc (time - 1 / 128) time, ∃ right ∈ Icc time (time + 1 / 128),
      right - left ≤ 1 / 128 ∧ ∀ label ∈ labels,
        |height (logRadius param left) label| ≤ boundary ∧ |height (logRadius param right) label| ≤ boundary := by
  let good : Set ℝ := {clock | ∀ label ∈ labels, |height (logRadius param clock) label| ≤ boundary}
  have closed : IsClosed good := by
    simp only [good, ofPred_forall]
    apply isClosed_iInter
    intro label
    apply isClosed_iInter
    intro valid
    have sample : Continuous (fun clock => (logRadius param clock, label)) :=
      (logRadius_continuous positive).prodMk continuous_const
    have along := continuous.comp_continuous sample (fun _ => ⟨mem_univ _, valid⟩)
    exact isClosed_le along.abs continuous_const
  have intervals := timeStrip_eq_Icc (param := param) positive.le (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (0 : ℝ) < 11)
  have bracket (clock : ℝ) (inCore : clock ∈ Icc (stripTime param (3 / 8)) (stripTime param 11)) :
      ∃ left ∈ Icc (clock - 1 / 128) clock ∩ good, ∃ right ∈ Icc clock (clock + 1 / 128) ∩ good, True := by
    rw [← intervals] at inCore
    have window := coreTime_buffer ⟨positive.le, upper⟩ inCore (width := 1 / 128) le_rfl
    have buffer := window (show clock ∈ Icc (clock - 1 / 128) (clock + 1 / 128) by constructor <;> linarith)
    have large : 1 / 3 ≤ radialVariable param clock := buffer.1
    have radius : Real.exp (logRadius param clock) = radialVariable param clock := by
      rw [logRadius, max_eq_right large, Real.exp_log (lt_of_lt_of_le (by norm_num) large)]
    obtain ⟨left, right, leftAt, rightAt, endpoints⟩ := slices (logRadius param clock) (by rw [radius]; exact inCore)
    change timeAt param left ∈ Icc (timeAt param (logRadius param clock) - 1 / 128) (timeAt param (logRadius param clock)) at leftAt
    change timeAt param right ∈ Icc (timeAt param (logRadius param clock)) (timeAt param (logRadius param clock) + 1 / 128) at rightAt
    rw [clock_log positive buffer] at leftAt rightAt
    have inverse (logq : ℝ) (near : timeAt param logq ∈ Icc (clock - 1 / 128) (clock + 1 / 128)) :
        logRadius param (timeAt param logq) = logq := by
      rw [logRadius, max_eq_right (window near).1, radius_time positive, Real.log_exp]
    have leftEq := inverse left ⟨leftAt.1, leftAt.2.trans rightAt.1 |>.trans rightAt.2⟩
    have rightEq := inverse right ⟨leftAt.1.trans (leftAt.2.trans rightAt.1), rightAt.2⟩
    refine ⟨_, ⟨leftAt, ?_⟩, _, ⟨rightAt, ?_⟩, trivial⟩
    · intro label valid; rw [leftEq]; exact (endpoints label valid).1
    · intro label valid; rw [rightEq]; exact (endpoints label valid).2
  obtain ⟨left, leftAt, right, rightAt, width⟩ := adjacent closed (core_width positive upper) bracket (intervals ▸ core)
  exact ⟨left, leftAt.1, right, rightAt.1, width, fun label valid => ⟨leftAt.2 label valid, rightAt.2 label valid⟩⟩

end Cartan.FoldedCoreSlabAdjacentSlices
