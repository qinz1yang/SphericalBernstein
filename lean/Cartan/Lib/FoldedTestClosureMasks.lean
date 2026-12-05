import Cartan.Lib.ChamberTrialClipEnergy
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Cartan.FoldedTestClosureMasks

open Folded SharpContinuation ChamberTrialCutoff ChamberTrialClipEnergy
open MovingWindowForms CylinderTailWeight

abbrev edge : ℝ := π / 6

def radial (index : ℕ) (time : ℝ) :=
  smoothTransition ((index : ℝ) + 1 + time) * smoothTransition ((index : ℝ) + 1 - time)

def angular (index : ℕ) := clip edge index (fun _ => 1)

theorem radial_smooth (index : ℕ) : ContDiff ℝ ∞ (radial index) := by
  unfold radial
  exact (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem radial_mem (index : ℕ) (time : ℝ) : radial index time ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

def band (index : ℕ) : Set ℝ := Icc (-((index : ℝ) + 1)) ((index : ℝ) + 1)

theorem radial_support (index : ℕ) : Function.support (radial index) ⊆ band index := by
  intro time ht
  constructor <;> by_contra! outside
  · exact ht (by simp [radial, smoothTransition.zero_of_nonpos (by linarith : (index : ℝ) + 1 + time ≤ 0)])
  · exact ht (by simp [radial, smoothTransition.zero_of_nonpos (by linarith : (index : ℝ) + 1 - time ≤ 0)])

theorem radial_eventually (time : ℝ) : ∀ᶠ index : ℕ in atTop, radial index =ᶠ[𝓝 time] fun _ => 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop |time|] with index hi
  have lo : -(index : ℝ) < time := by linarith [neg_le_abs time]
  have up : time < (index : ℝ) := (le_abs_self _).trans_lt hi
  filter_upwards [lt_mem_nhds lo, gt_mem_nhds up] with value lower upper
  simp [radial, smoothTransition.one_of_one_le (by linarith : 1 ≤ (index : ℝ) + 1 + value),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ (index : ℝ) + 1 - value)]

theorem radial_deriv_bound : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ index time, |deriv (radial index) time| ≤ bound := by
  obtain ⟨gain, hg, bound⟩ := exists_transition_bound
  refine ⟨2 * gain, by positivity, ?_⟩
  intro index time
  let base := (index : ℝ) + 1
  have hd (arg : ℝ) := (smoothTransition.contDiff.differentiable (n := 1) one_ne_zero arg).hasDerivAt
  have ha := (hd (base + time)).comp time ((hasDerivAt_id time).const_add base)
  have hb := (hd (base - time)).comp time ((hasDerivAt_id time).const_sub base)
  have hh := (ha.mul hb).deriv
  change deriv (radial index) time = _ at hh
  rw [hh]
  simp only [Function.comp_apply, mul_one, mul_neg_one]
  calc
    _ ≤ |deriv smoothTransition (base + time) * smoothTransition (base - time)| +
          |smoothTransition (base + time) * -deriv smoothTransition (base - time)| := abs_add_le ..
    _ ≤ gain * 1 + 1 * gain := by
      simp only [abs_mul,abs_neg,abs_of_nonneg (smoothTransition.nonneg _)]
      exact add_le_add (mul_le_mul (bound _) (smoothTransition.le_one _) (smoothTransition.nonneg _) hg)
        (mul_le_mul (smoothTransition.le_one _) (bound _) (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem angular_smooth (index : ℕ) : ContDiff ℝ ∞ (angular index) := clip_smooth contDiff_const _ _

theorem angular_mem (index : ℕ) (label : ℝ) : angular index label ∈ Icc 0 1 := by
  obtain ⟨lo, hi⟩ := wall_mem index label
  obtain ⟨lo', hi'⟩ := wall_mem index (edge - label)
  simpa only [angular,clip,one_mul,mem_Icc] using And.intro (mul_nonneg lo lo') (mul_le_one₀ hi lo' hi')

theorem angular_eventually {label : ℝ} (inside : label ∈ Ioo 0 edge) :
    ∀ᶠ index : ℕ in atTop, angular index =ᶠ[𝓝 label] fun _ => 1 :=
  clip_eventually inside (fun _ _ => 1)

def trunc (rad ang : ℝ → ℝ) (speed : Field ℝ) : Field ℝ :=
  fun time label => rad time * ang label * speed time label

theorem trunc_test {speed : Field ℝ} (smooth : ChamberSmooth speed) (ri ai : ℕ) :
    Function.uncurry (trunc (radial ri) (angular ai) speed) ∈ chamberTests := by
  let field := Function.uncurry (trunc (radial ri) (angular ai) speed)
  let gap := exp (-2 * width ai)
  let box := band ri ×ˢ Icc gap (edge - gap)
  have comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have supp : Function.support field ⊆ box := by
    intro point member
    have factors := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp member).1
    exact ⟨radial_support ri factors.1, clip_support _ _ _ factors.2⟩
  have strip : box ⊆ (univ : Set ℝ) ×ˢ Ioo 0 edge := by
    intro point hp
    exact ⟨mem_univ _, (exp_pos _).trans_le hp.2.1, hp.2.2.trans_lt (sub_lt_self _ (exp_pos _))⟩
  refine Submodule.subset_span ⟨contDiff_iff_contDiffAt.mpr ?_,
    HasCompactSupport.of_support_subset_isCompact comp supp, (closure_minimal supp comp.isClosed).trans strip⟩
  intro point
  by_cases hp : point ∈ box
  · have hs := strip hp
    exact (((radial_smooth ri).comp contDiff_fst).contDiffAt.mul
      (((angular_smooth ai).comp contDiff_snd).contDiffAt)).mul
      ((smooth point hs).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hs))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [comp.isClosed.isOpen_compl.mem_nhds hp] with arg outside
    exact Classical.not_not.mp (fun h => outside (supp h))

theorem mass_rate_sq_integrable {param : ℝ} (positive : 0 < param) (small : param ≤ 1) :
    Integrable (fun time => radialMass param time * timeRate param time ^ 2) := by
  let power := -(5 + 3 / param) / 2 + 1 / 2
  have exponent : power ≤ -3 := by
    have hp : 3 ≤ 3 / param := (le_div_iff₀ positive).2 (by linarith)
    dsimp [power]; linarith
  let base := fun time : ℝ => 1 + param * exp (-2 * time)
  have hb (time : ℝ) : 1 ≤ base time := le_add_of_nonneg_right (mul_pos positive (exp_pos _)).le
  have pos (time : ℝ) : 0 < base time := zero_lt_one.trans_le (hb time)
  have eqn (time : ℝ) : radialMass param time * timeRate param time ^ 2 = exp (-5 * time) * base time ^ power := by
    have rate := (zero_lt_one.trans_le (rate_ge_one positive.le time)).ne'
    rw [radialMass, div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ rate]
    change (_ * (if param = 0 then _ else base time ^ _)) * √(1 + param / exp (2 * time)) = _
    have inside : 1 + param / exp (2*time) = base time := by
      rw [div_eq_mul_inv, ← exp_neg]; congr 3 <;> ring
    rw [ite_eq_right positive.ne', inside, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add (pos time)]
  have meas := ((mass_continuous positive.le).mul ((rate_continuous param).pow 2)).aestronglyMeasurable (μ := volume)
  have normeq (time : ℝ) : ‖radialMass param time * timeRate param time ^ 2‖ = exp (-5 * time) * base time ^ power := by
    rw [Real.norm_of_nonneg (mul_nonneg (mass_nonneg positive.le _) (sq_nonneg _)), eqn]
  have left : IntegrableOn (fun time => radialMass param time * timeRate param time ^ 2) (Iic 0) := by
    apply ((integrableOn_exp_Iic 0).const_mul (param⁻¹ ^ 3)).mono' meas.restrict
    apply Eventually.of_forall
    intro time
    change ‖radialMass param time * timeRate param time ^ 2‖ ≤ _
    rw [normeq]
    have hpos := mul_pos positive (exp_pos (-2 * time))
    calc
      _ ≤ exp (-5 * time) * base time ^ (-(3 : ℝ)) := by gcongr; exact hb _
      _ ≤ exp (-5 * time) * (param * exp (-2 * time)) ^ (-(3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hpos (by dsimp [base]; linarith) (by norm_num)) (exp_pos _).le
      _ = _ := by
        rw [rpow_neg hpos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast, mul_pow,
          ← exp_nat_mul, mul_inv, ← exp_neg, mul_left_comm, ← exp_add]
        norm_num; ring_nf <;> simp
  have right : IntegrableOn (fun time => radialMass param time * timeRate param time ^ 2) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-5 : ℝ) < 0) 0).mono' meas.restrict
    apply Eventually.of_forall
    intro time
    change ‖radialMass param time * timeRate param time ^ 2‖ ≤ _
    rw [normeq]
    exact mul_le_of_le_one_right (exp_pos _).le (rpow_le_one_of_one_le_of_nonpos (hb _) (by linarith))
  simpa using left.union right

end Cartan.FoldedTestClosureMasks
