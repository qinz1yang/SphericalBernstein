import Cartan.Spec.folded_axial_signed_ratio_comparison

namespace Cartan.Proof

open Set FoldedAxialBarrierContact

private theorem axialRatio_profileBounds {radius : ℝ} (hrad : radius ∈ Icc (0 : ℝ) (3 / 8)) :
    7 / 16 ≤ profile radius ∧ profile radius ≤ 1 := by
  rcases hrad with ⟨hlow, hhigh⟩
  unfold profile
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) (show 0 ≤ 3 / 8 + radius by linarith)]
  · nlinarith [sq_nonneg radius]

private theorem axialRatio_extendBound {value : ℝ × ℝ → ℝ} (hcont : ContinuousOn value collar)
    {label bound : ℝ} (hlabel : label ∈ Icc (0 : ℝ) (Real.pi / 6))
    (hbound : ∀ radius ∈ Ioc (0 : ℝ) (3 / 8), |value (radius, label)| ≤ bound)
    {radius : ℝ} (hrad : radius ∈ Icc (0 : ℝ) (3 / 8)) : |value (radius, label)| ≤ bound := by
  have hclosure : closure (Ioc (0 : ℝ) (3 / 8)) = Icc 0 (3 / 8) := closure_Ioc (by norm_num)
  have hslice : ContinuousOn (fun rad : ℝ => value (rad, label)) (Icc 0 (3 / 8)) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hmem => ⟨hmem, hlabel⟩)
  exact le_on_closure (f := fun rad => |value (rad, label)|) (g := fun _ => bound) hbound
    (by simpa only [hclosure] using hslice.abs) continuousOn_const
    (by simpa only [hclosure] using hrad)

theorem folded_axial_signed_ratio_comparison : Cartan.Spec.folded_axial_signed_ratio_comparison := by
  intro height value hext hodd size boundary threshold _ _ hthreshold hsize hboundary hsupports
  have signedLabel {label : ℝ} (hlabel : label ∈ Icc (0 : ℝ) (Real.pi / 6)) :
      label ∈ SharpContinuation.labels := ⟨(neg_nonpos.mpr (by positivity)).trans hlabel.1, hlabel.2⟩
  have zeroLabel : (0 : ℝ) ∈ Icc 0 (Real.pi / 6) := ⟨le_rfl, by positivity⟩
  have atRadius {radius label : ℝ} (hmem : (radius, label) ∈ collar) (hpos : 0 < radius) :
      value (radius, label) = height (Real.log radius) label := by
    simpa only [Real.exp_log hpos] using
      hext.2 (Real.log radius) label (by simpa only [Real.exp_log hpos] using hmem)
  have collarBound (point : ℝ × ℝ) (hmem : point ∈ collar) : |value point| ≤ size := by
    refine axialRatio_extendBound hext.1 hmem.2 ?_ hmem.1
    intro radius hrad
    rw [atRadius (label := point.2) ⟨⟨hrad.1.le, hrad.2⟩, hmem.2⟩ hrad.1]
    exact hsize _ _ (by simpa only [Real.exp_log hrad.1, mem_Iic] using hrad.2) (signedLabel hmem.2)
  have seam {radius : ℝ} (hrad : radius ∈ Icc (0 : ℝ) (3 / 8)) : value (radius, 0) = 0 := by
    apply abs_eq_zero.mp
    refine le_antisymm (axialRatio_extendBound hext.1 zeroLabel ?_ hrad) (abs_nonneg _)
    intro rad hpos
    rw [atRadius (label := 0) ⟨⟨hpos.1.le, hpos.2⟩, zeroLabel⟩ hpos.1]
    have hzero := hodd (Real.log rad) 0 (signedLabel zeroLabel)
    rw [neg_zero] at hzero
    have hvanish : height (Real.log rad) 0 = 0 := by linarith
    simp [hvanish]
  let ratio (point : ℝ × ℝ) := value point / profile point.1
  have profilePos {point : ℝ × ℝ} (hmem : point ∈ collar) : 0 < profile point.1 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 16) (axialRatio_profileBounds hmem.1).1
  have hprofile : Continuous (fun point : ℝ × ℝ => profile point.1) := by
    unfold profile
    fun_prop
  have hratio : ContinuousOn (fun point => |ratio point|) collar :=
    (hext.1.div hprofile.continuousOn (fun _ hmem => (profilePos hmem).ne')).abs
  have hcompact : IsCompact collar := isCompact_Icc.prod isCompact_Icc
  have hnonempty : collar.Nonempty := ⟨(0, 0), ⟨le_rfl, by norm_num⟩, zeroLabel⟩
  obtain ⟨site, hsite, hmax⟩ := hcompact.exists_isMaxOn hnonempty hratio
  let amp := ratio site
  have dominates (point : ℝ × ℝ) (hmem : point ∈ collar) : |ratio point| ≤ |amp| :=
    isMaxOn_iff.mp hmax point hmem
  have factorValue (point : ℝ × ℝ) (hmem : point ∈ collar) : ratio point * profile point.1 = value point :=
    div_mul_cancel₀ _ (profilePos hmem).ne'
  have absValue (point : ℝ × ℝ) (hmem : point ∈ collar) : |value point| = |ratio point| * profile point.1 := by
    calc
      |value point| = |ratio point * profile point.1| := congrArg abs (factorValue point hmem).symm
      _ = _ := by rw [abs_mul, abs_of_pos (profilePos hmem)]
  have scaleBound {bound : ℝ} (hval : |value site| ≤ bound) : |amp| ≤ (16 / 7) * bound := by
    rw [absValue site hsite] at hval
    change |amp| * profile site.1 ≤ bound at hval
    linarith [mul_le_mul_of_nonneg_left (axialRatio_profileBounds hsite.1).1 (abs_nonneg amp)]
  have ampBound : |amp| ≤ max ((16 / 7) * boundary) threshold := by
    by_cases hzero : amp = 0
    · simpa only [hzero, abs_zero] using hthreshold.trans (le_max_right ((16 / 7) * boundary) threshold)
    by_cases hedge : site.1 = 3 / 8
    · refine le_trans (scaleBound ?_) (le_max_left _ _)
      have hrad : 0 < site.1 := by rw [hedge]; norm_num
      have heval := atRadius (radius := site.1) (label := site.2) hsite hrad
      change |value (site.1, site.2)| ≤ boundary
      rw [heval]
      exact hboundary _ _ (by simpa only [Real.exp_log hrad, mem_singleton_iff] using hedge) (signedLabel hsite.2)
    · have hlabel : 0 < site.2 := by
        by_contra! hnonpos
        have heq := le_antisymm hnonpos hsite.2.1
        have hval : value site = 0 :=
          (congrArg (fun label => value (site.1, label)) heq).trans (seam hsite.1)
        exact hzero (by simp [amp, ratio, hval])
      refine le_trans (hsupports amp site (abs_pos.mpr hzero) (scaleBound (collarBound site hsite)) ?_)
        (le_max_right _ _)
      refine ⟨⟨hsite.1.1, lt_of_le_of_ne hsite.1.2 hedge⟩, ⟨hlabel, hsite.2.2⟩, (factorValue site hsite).symm, ?_⟩
      intro other hother
      have hprod : amp * ratio other ≤ amp * amp := calc
        amp * ratio other ≤ |amp * ratio other| := le_abs_self _
        _ = |amp| * |ratio other| := abs_mul _ _
        _ ≤ |amp| * |amp| := mul_le_mul_of_nonneg_left (dominates other hother) (abs_nonneg amp)
        _ = amp * amp := by rw [← abs_mul, abs_mul_self]
      calc
        amp * (value other - amp * profile other.1) = (amp * ratio other - amp * amp) * profile other.1 := by
          rw [← factorValue other hother]
          ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hprod) (profilePos hother).le
  have halfBound (logq label : ℝ) (hrad : Real.exp logq ≤ 3 / 8) (hlabel : label ∈ Icc 0 (Real.pi / 6)) :
      |height logq label| ≤ max ((16 / 7) * boundary) threshold := by
    have hmem : (Real.exp logq, label) ∈ collar := ⟨⟨(Real.exp_pos _).le, hrad⟩, hlabel⟩
    rw [← hext.2 logq label hmem, absValue _ hmem]
    exact (mul_le_of_le_one_right (abs_nonneg _) (axialRatio_profileBounds hmem.1).2).trans
      ((dominates _ hmem).trans ampBound)
  intro logq label hrad hlabel
  rcases le_total 0 label with hpos | hneg
  · exact halfBound logq label hrad ⟨hpos, hlabel.2⟩
  · have hreflect : -label ∈ Icc 0 (Real.pi / 6) := ⟨neg_nonneg.mpr hneg, by linarith [hlabel.1]⟩
    simpa only [hodd logq label hlabel, abs_neg] using halfBound logq (-label) hrad hreflect

end Cartan.Proof
