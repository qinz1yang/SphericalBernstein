import Cartan.Lib.FoldedOddChamberTestPath
import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Real Set Function MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedChamberAreaWindow

open Folded PhysicalChamberForms CylinderChamberDensity

structure Window where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  width : left < right
  above : 0 < bottom
  height : bottom < top
  below : top < π/6

namespace Window

def region (box : Window) := Ioo box.left box.right ×ˢ Ioo box.bottom box.top

def closed (box : Window) := Icc box.left box.right ×ˢ Icc box.bottom box.top

def scaleX (box : Window) := (box.right - box.left) / (π/2)

def scaleZ (box : Window) := (box.top - box.bottom) / (π/6)

def chart (box : Window) (site : ℝ × ℝ) := (box.scaleX * site.1 + box.left,box.scaleZ * site.2 + box.bottom)

def integral (box : Window) (field : ℝ × ℝ → ℝ) := ∫ time in box.left..box.right,
  ∫ label in box.bottom..box.top, field (time,label)

theorem scale_pos (box : Window) : 0 < box.scaleX ∧ 0 < box.scaleZ :=
  ⟨div_pos (sub_pos.mpr box.width) (by positivity), div_pos (sub_pos.mpr box.height) (by positivity)⟩

theorem ends (box : Window) : box.scaleX * (π/2) + box.left = box.right ∧ box.scaleZ * (π/6) + box.bottom = box.top := by
  dsimp only [scaleX,scaleZ]; constructor <;> field_simp [Real.pi_ne_zero] <;> ring

theorem closed_inside (box : Window) : box.closed ⊆ strip := fun _ h => ⟨trivial,box.above.trans_le h.2.1,h.2.2.trans_lt box.below⟩

theorem chart_smooth (box : Window) : ContDiff ℝ ∞ box.chart := by unfold chart; fun_prop

theorem chart_inj (box : Window) : Injective box.chart := by
  intro first second eqn
  apply Prod.ext
  · exact mul_left_cancel₀ box.scale_pos.1.ne' (add_right_cancel (congrArg Prod.fst eqn))
  · exact mul_left_cancel₀ box.scale_pos.2.ne' (add_right_cancel (congrArg Prod.snd eqn))

theorem chart_closed (box : Window) : MapsTo box.chart (Icc (0:ℝ) (π/2) ×ˢ Icc (0:ℝ) (π/6)) box.closed := by
  intro site member
  have xh := mul_le_mul_of_nonneg_left member.1.2 box.scale_pos.1.le
  have zh := mul_le_mul_of_nonneg_left member.2.2 box.scale_pos.2.le
  exact ⟨⟨le_add_of_nonneg_left (mul_nonneg box.scale_pos.1.le member.1.1), by change box.scaleX * site.1 + box.left ≤ _; linarith only [xh,box.ends.1]⟩,
    ⟨le_add_of_nonneg_left (mul_nonneg box.scale_pos.2.le member.2.1), by change box.scaleZ * site.2 + box.bottom ≤ _; linarith only [zh,box.ends.2]⟩⟩

theorem chart_image (box : Window) : box.chart '' chamber = box.region := by
  ext site
  constructor
  · rintro ⟨point,inside,rfl⟩
    exact ⟨⟨lt_add_of_pos_left _ (mul_pos box.scale_pos.1 inside.1.1),
        by change box.scaleX * point.1 + box.left < _; linarith only [mul_lt_mul_of_pos_left inside.1.2 box.scale_pos.1,box.ends.1]⟩,
      ⟨lt_add_of_pos_left _ (mul_pos box.scale_pos.2 inside.2.1),
        by change box.scaleZ * point.2 + box.bottom < _; linarith only [mul_lt_mul_of_pos_left inside.2.2 box.scale_pos.2,box.ends.2]⟩⟩
  · intro inside
    refine ⟨((site.1-box.left)/box.scaleX,(site.2-box.bottom)/box.scaleZ), ⟨⟨div_pos (sub_pos.mpr inside.1.1) box.scale_pos.1, ?_⟩,
      ⟨div_pos (sub_pos.mpr inside.2.1) box.scale_pos.2, ?_⟩⟩, ?_⟩
    · apply (div_lt_iff₀ box.scale_pos.1).mpr; linarith [box.ends.1,inside.1.2]
    · apply (div_lt_iff₀ box.scale_pos.2).mpr; linarith [box.ends.2,inside.2.2]
    · apply Prod.ext <;> dsimp [chart] <;> field_simp [box.scale_pos.1.ne',box.scale_pos.2.ne'] <;> ring

theorem change_variables (box : Window) (field : ℝ × ℝ → ℝ) :
    chamberIntegral (fun beta label => (box.scaleX * box.scaleZ) * field (box.chart (beta,label))) = box.integral field := by
  have inner (beta : ℝ) : (∫ z in (0:ℝ)..(π/6), (box.scaleX * box.scaleZ) * field (box.chart (beta,z))) =
      box.scaleX * ∫ label in box.bottom..box.top, field (box.scaleX * beta + box.left,label) := by
    simp only [chart,mul_assoc,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.mul_integral_comp_mul_add (f := fun z => field (box.scaleX * beta + box.left,z)),mul_zero,zero_add,box.ends.2]
  unfold chamberIntegral integral
  simp_rw [inner,intervalIntegral.integral_const_mul]
  exact (intervalIntegral.mul_integral_comp_mul_add (f := fun time => ∫ label in box.bottom..box.top, field (time,label))
    (a := 0) (b := π/2) (c := box.scaleX) (d := box.left)).trans (by rw [mul_zero,zero_add,box.ends.1])

theorem integral_eq (box : Window) {field : ℝ × ℝ → ℝ} (hi : IntegrableOn field box.region) :
    box.integral field = ∫ site in box.region, field site := by
  simp only [integral,intervalIntegral.integral_of_le box.width.le, intervalIntegral.integral_of_le box.height.le,
    integral_Ioc_eq_integral_Ioo]
  rw [IntegrableOn,region, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [region, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (integral_prod _ hi).symm

theorem integrable (box : Window) {field : ℝ × ℝ → ℝ} (hc : ContinuousOn field box.closed) : IntegrableOn field box.region :=
  (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem restrict_integral (box : Window) {field : ℝ × ℝ → ℝ} (vanish : ∀ site ∉ box.region, field site = 0) :
    (∫ time : ℝ, ∫ label in (0:ℝ)..(π/6), field (time,label)) = box.integral field := by
  have labelEq (time : ℝ) : (∫ label in (0:ℝ)..(π/6), field (time,label)) = ∫ label in box.bottom..box.top, field (time,label) := by
    rw [intervalIntegral.integral_of_le (by positivity),intervalIntegral.integral_of_le box.height.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc box.above.le box.below.le)
    intro label member; apply vanish; exact fun h => member.2 ⟨h.2.1,h.2.2.le⟩
  simp_rw [labelEq]
  apply Eq.symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro time member
  by_contra out
  apply member
  apply intervalIntegral.integral_zero_ae
  exact Filter.Eventually.of_forall fun label _ => vanish _ (fun h => out ⟨h.1.1,h.1.2.le⟩)

end Window

theorem exists_window (test : chamberTests) : ∃ box : Window, tsupport test.val ⊆ box.region := by
  have facts := test_properties test
  have compact := facts.2.1
  obtain ⟨bound,bounds⟩ := compact.exists_bound_of_continuousOn (f := Prod.fst) continuous_fst.continuousOn
  obtain ⟨low,pos,lower⟩ := compact.exists_forall_le' continuous_snd.continuousOn (fun site member => (facts.2.2 member).2.1)
  obtain ⟨negHigh,negTop,negUpper⟩ := compact.exists_forall_le' (a := -(π/6 : ℝ)) continuous_snd.neg.continuousOn
    (fun site member => neg_lt_neg (facts.2.2 member).2.2)
  let high : ℝ := -negHigh
  have top : high < π/6 := by dsimp [high]; linarith
  have upper (site : ℝ × ℝ) (hs : site ∈ tsupport test.val) : site.2 ≤ high := by
    dsimp [high]; linarith [show negHigh ≤ -site.2 from negUpper site hs]
  let left := -(1+|bound|)
  let right := 1+|bound|
  let bottom := min (π/18) (low/2)
  let ceiling := max (π/9) ((high+π/6)/2)
  refine ⟨⟨left,right,bottom,ceiling,by dsimp [left,right]; linarith [abs_nonneg bound],
    lt_min (by positivity) (by positivity), (min_le_left ..).trans_lt ((show π/18 < π/9 by linarith [pi_pos]).trans_le (le_max_left ..)),
    max_lt (by linarith [pi_pos]) (by linarith)⟩, ?_⟩
  intro site member
  have norm := bounds site member
  rw [Real.norm_eq_abs] at norm
  have labs := abs_le.mp (norm.trans (le_abs_self bound))
  exact ⟨⟨by change -(1+|bound|) < site.1; linarith [labs.1],by change site.1 < 1+|bound|; linarith [labs.2]⟩,
    ⟨(min_le_right ..).trans_lt ((show low/2 < low by linarith).trans_le (lower site member)),
      ((upper site member).trans_lt (show high < (high+π/6)/2 by linarith)).trans_le (le_max_right ..)⟩⟩

end Cartan.FoldedChamberAreaWindow
