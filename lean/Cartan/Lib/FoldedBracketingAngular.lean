import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.FoldedContactFrameCalculus
import Cartan.Lib.SignedStripBarrierCalculus

noncomputable section

open Set MeasureTheory Real
open scoped ContDiff

namespace Cartan.FoldedBracketingAngular

open AngularCylinder SharpContinuation

abbrev edge : ℝ := π / 6
abbrev offset : ℝ := 1 / 10 ^ 15
abbrev factor : ℝ := 1 - offset

def inward (label : ℝ) := factor * label + offset * (edge / 2)

theorem inward_mem {label : ℝ} (hl : label ∈ angularChamber) : inward label ∈ Ioo 0 edge := by
  change 0 ≤ label ∧ label ≤ π / 6 at hl
  dsimp [inward, factor, offset, edge]
  constructor <;> linarith [hl.1, hl.2, pi_pos]

theorem inward_weight {label : ℝ} (hl : label ∈ angularChamber) :
    factor * (3 * cos (3 * label)) ≤ 3 * cos (3 * inward label) := by
  have hlabel : 3 * label ∈ Icc (-(π / 2)) (π / 2) := by
    change 0 ≤ label ∧ label ≤ π / 6 at hl
    constructor <;> linarith [hl.1, hl.2, pi_pos]
  have hmid : 3 * (edge / 2) ∈ Icc (-(π / 2)) (π / 2) := by constructor <;> dsimp [edge] <;> linarith [pi_pos]
  have bound := strictConcaveOn_cos_Icc.concaveOn.2 hlabel hmid (by norm_num : 0 ≤ factor)
    (by norm_num : 0 ≤ offset) (by norm_num : factor + offset = 1)
  simp only [smul_eq_mul] at bound
  rw [show 3 * inward label = factor * (3 * label) + offset * (3 * (edge / 2)) by unfold inward; ring]
  linarith only [bound, mul_nonneg (by norm_num : 0 ≤ offset) (cos_nonneg_of_mem_Icc hmid)]

def profile (locate : ℝ → ℝ) (height : Field ℝ) (point : ℝ × ℝ) :=
  height (locate point.1) (inward point.2) - height (locate point.1) (inward 0)

theorem zero_mem : (0 : ℝ) ∈ angularChamber := ⟨le_rfl, by positivity⟩

theorem height_at {height : Field ℝ} (smooth : ChamberSmooth height) (time : ℝ)
    {label : ℝ} (hl : label ∈ Ioo 0 edge) : ContDiffAt ℝ 1 (Function.uncurry height) (time,label) :=
  ((smooth (time,label) ⟨mem_univ _,hl⟩).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _,hl⟩)).of_le (by simp)

theorem profile_regular {locate : ℝ → ℝ} {height : Field ℝ} {time label : ℝ}
    (smooth : ChamberSmooth height) (ht : ContDiffAt ℝ 1 locate time) (hl : label ∈ angularChamber) :
    ContDiffAt ℝ 1 (profile locate height) (time,label) := by
  have hin : ContDiff ℝ 1 inward := by unfold inward; fun_prop
  exact ((height_at smooth (locate time) (inward_mem hl)).comp (time,label)
    ((ht.comp (time,label) contDiffAt_fst).prodMk (hin.contDiffAt.comp (time,label) contDiffAt_snd))).sub
    ((height_at smooth (locate time) (inward_mem zero_mem)).comp (time,label)
      ((ht.comp (time,label) contDiffAt_fst).prodMk contDiffAt_const))

theorem height_deriv {height : Field ℝ} (smooth : ChamberSmooth height) (time : ℝ)
    {label : ℝ} (hl : label ∈ Ioo 0 edge) :
    HasDerivAt (height time) (derivAxis 1 height time label) label := by
  exact ((height_at smooth time hl).comp label (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by norm_num) |>.hasDerivAt

theorem profile_slope {locate : ℝ → ℝ} {height : Field ℝ} {time label : ℝ}
    (smooth : ChamberSmooth height) (ht : ContDiffAt ℝ 1 locate time) (hl : label ∈ angularChamber) :
    fderiv ℝ (profile locate height) (time,label) (0,1) =
      factor * derivAxis 1 height (locate time) (inward label) := by
  have hint : HasDerivAt inward factor label := by
    unfold inward
    exact (hasDerivAt_const_mul factor).add_const _
  have one := ((height_deriv smooth (locate time) (inward_mem hl)).comp label hint).sub_const
    (height (locate time) (inward 0))
  have two := ((profile_regular smooth ht hl).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    label ((hasDerivAt_const label time).prodMk (hasDerivAt_id label))
  simpa only [mul_comm] using two.unique one

theorem slice_energy_le {locate : ℝ → ℝ} {height : Field ℝ} {time : ℝ}
    (smooth : ChamberSmooth height) (ht : ContDiffAt ℝ 1 locate time) (density : ℝ → ℝ)
    (cont : ContinuousOn density (Ioo 0 edge)) (integrable : IntervalIntegrable density volume 0 edge)
    (nonneg : ∀ label ∈ Ioo 0 edge, 0 ≤ density label)
    (dominates : ∀ label ∈ Ioo 0 edge,
      derivAxis 1 height (locate time) label ^ 2 * (3 * cos (3 * label)) ≤ density label) :
    chamberSliceEnergy (profile locate height) time ≤ ∫ label in (0 : ℝ)..edge, density label := by
  let slope := fun label : ℝ => fderiv ℝ (profile locate height) (time,label) (0,1)
  have sc : ContinuousOn slope angularChamber := by
    intro label hl
    exact (((profile_regular smooth ht hl).continuousAt_fderiv (by simp)).comp
      (Continuous.prodMk_right time).continuousAt |>.clm_apply (g := fun _ => (0,1))
        continuousAt_const).continuousWithinAt
  have wcont : Continuous (fun label : ℝ => 3 * cos (3 * label)) := by fun_prop
  have hin : Continuous inward := by unfold inward; fun_prop
  have dc := cont.comp hin.continuousOn (fun _ hl => inward_mem hl)
  have he : (0 : ℝ) ≤ edge := by positivity
  have hi : inward 0 ≤ inward edge := by dsimp [inward]; linarith [pi_pos]
  have ee : edge ∈ angularChamber := ⟨he,le_rfl⟩
  unfold chamberSliceEnergy
  rw [show angularChamber = Icc 0 edge from rfl, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le he]
  calc
    _ ≤ ∫ label in (0 : ℝ)..edge, factor * density (inward label) := by
      apply intervalIntegral.integral_mono_on he (((sc.pow 2).mul wcont.continuousOn).intervalIntegrable_of_Icc he)
        ((continuousOn_const.mul dc).intervalIntegrable_of_Icc he)
      intro label hl
      change (fderiv ℝ (profile locate height) (time,label) (0,1)) ^ 2 * (3 * cos (3 * label)) ≤ factor * density (inward label)
      rw [profile_slope smooth ht hl]
      let val := derivAxis 1 height (locate time) (inward label)
      calc
        _ = factor * (val ^ 2 * (factor * (3 * cos (3 * label)))) := by dsimp [val]; ring
        _ ≤ factor * (val ^ 2 * (3 * cos (3 * inward label))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inward_weight hl) (sq_nonneg val)) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left (dominates _ (inward_mem hl)) (by norm_num)
    _ = ∫ label in inward 0..inward edge, density label := by
      rw [intervalIntegral.integral_const_mul]
      exact intervalIntegral.mul_integral_comp_mul_add ..
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (inward_mem zero_mem).1.le hi (inward_mem ee).2.le _ integrable
      change ∀ᵐ label ∂volume.restrict (Ioc 0 edge), 0 ≤ density label
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne edge] with label hne hl
      exact nonneg _ ⟨hl.1, lt_of_le_of_ne hl.2 hne⟩

theorem recover_height {height : ℝ → ℝ} (cont : ContinuousOn height angularChamber)
    (smooth : DifferentiableOn ℝ height (Ioo 0 edge)) (seam : height 0 = 0)
    (speed : ∀ label ∈ Ioo 0 edge, |deriv height label| ≤ 2)
    {bound : ℝ} (small : ∀ label ∈ angularChamber, |height (inward label) - height (inward 0)| ≤ bound)
    (label : ℝ) (hl : label ∈ angularChamber) : |height label| ≤ bound + 4 * offset := by
  have ordered {low high : ℝ} (lo : 0 ≤ low) (between : low < high) (hi : high ≤ edge) :
      |height high - height low| ≤ 2 * (high - low) := by
    obtain ⟨mid,hm,eqn⟩ := exists_deriv_eq_slope height between (cont.mono (Icc_subset_Icc lo hi))
      (smooth.mono (Ioo_subset_Ioo lo hi))
    have hb := speed _ ⟨lo.trans_lt hm.1,hm.2.trans_le hi⟩
    rw [eqn, abs_div, abs_of_pos (sub_pos.mpr between)] at hb
    exact (div_le_iff₀ (sub_pos.mpr between)).mp hb
  have diff {first second : ℝ} (hf : first ∈ angularChamber) (hs : second ∈ angularChamber) :
      |height first - height second| ≤ 2 * |first - second| := by
    rcases lt_trichotomy first second with low | same | high
    · rw [abs_sub_comm, abs_sub_comm first, abs_of_pos (sub_pos.mpr low)]
      exact ordered hf.1 low hs.2
    · simp [same]
    · rw [abs_of_pos (sub_pos.mpr high)]; exact ordered hs.1 high hf.2
  have displacement {arg : ℝ} (ha : arg ∈ angularChamber) : |arg - inward arg| ≤ offset := by
    change 0 ≤ arg ∧ arg ≤ π / 6 at ha
    rw [abs_le]; dsimp [inward, factor, edge, offset] <;> constructor <;> linarith [ha.1, ha.2, pi_lt_four, pi_pos]
  have d₁ := diff hl (Ioo_subset_Icc_self (inward_mem hl))
  have d₀ := diff zero_mem (Ioo_subset_Icc_self (inward_mem zero_mem))
  rw [seam, zero_sub, abs_neg] at d₀
  have tri := abs_add_le (height label - height (inward label)) (height (inward label) - height (inward 0))
  have tri' := abs_add_le (height label - height (inward 0)) (height (inward 0))
  rw [sub_add_sub_cancel] at tri
  rw [sub_add_cancel] at tri'
  linarith only [tri,tri', small label hl,d₁,d₀,displacement hl,displacement zero_mem]

end Cartan.FoldedBracketingAngular
