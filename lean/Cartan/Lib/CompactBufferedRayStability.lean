import Mathlib

noncomputable section

open Set Filter Function Topology Metric

namespace Cartan.CompactBufferedRayStability

theorem interval_root {value : ℝ → ℝ} {slope lower size : ℝ} (pos : 0 < lower) (sp : 0 < size)
    (steep : lower ≤ |slope|) (central : |value 0| < lower / 2 * size)
    (regular : ∀ x ∈ Icc (-size) size, DifferentiableAt ℝ value x ∧ |deriv value x - slope| ≤ lower / 2) :
    ∃ root ∈ Icc (-size) size, value root = 0 ∧ ∀ x ∈ Icc (-size) size, value x = 0 → x = root := by
  let band := Icc (-size) size
  have secant {x y : ℝ} (left : -size ≤ x) (lt : x < y) (right : y ≤ size) :
      ∃ rate, |rate - slope| ≤ lower/2 ∧ value y - value x = rate * (y-x) := by
    have incl : Icc x y ⊆ band := Icc_subset_Icc left right
    obtain ⟨z,hz,eqn⟩ := exists_deriv_eq_slope value lt
      (fun z hz => (regular z (incl hz)).1.continuousAt.continuousWithinAt)
      (fun z hz => (regular z (incl (Ioo_subset_Icc_self hz))).1.differentiableWithinAt)
    exact ⟨_,(regular z (incl (Ioo_subset_Icc_self hz))).2,((eq_div_iff (sub_pos.mpr lt).ne').mp eqn).symm⟩
  have cont : ContinuousOn value band := fun x hx => (regular x hx).1.continuousAt.continuousWithinAt
  obtain ⟨vl,hl,el⟩ := secant (x := -size) (y := 0) le_rfl (neg_lt_zero.mpr sp) sp.le
  obtain ⟨vr,hr,er⟩ := secant (x := 0) (y := size) (neg_nonpos.mpr sp.le) sp le_rfl
  rw [sub_neg_eq_add,zero_add] at el
  rw [sub_zero] at er
  obtain ⟨low,high⟩ := abs_lt.mp central
  obtain ⟨ll,lh⟩ := abs_le.mp hl
  obtain ⟨rl,rh⟩ := abs_le.mp hr
  have crosses : ∃ root ∈ band, value root = 0 := by
    rcases le_total 0 slope with sign | sign
    · rw [abs_of_nonneg sign] at steep
      apply intermediate_value_Icc (by linarith : -size ≤ size) cont
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_right (by linarith : lower/2 ≤ vl) sp.le],
        by nlinarith [mul_le_mul_of_nonneg_right (by linarith : lower/2 ≤ vr) sp.le]⟩
    · rw [abs_of_nonpos sign] at steep
      apply intermediate_value_Icc' (by linarith : -size ≤ size) cont
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_right (by linarith : vr ≤ -(lower/2)) sp.le],
        by nlinarith [mul_le_mul_of_nonneg_right (by linarith : vl ≤ -(lower/2)) sp.le]⟩
  obtain ⟨root,inside,zero⟩ := crosses
  refine ⟨root,inside,zero,?_⟩
  have distinct {x y : ℝ} (hx : x ∈ band) (hy : y ∈ band) (lt : x < y) : value x ≠ value y := by
    obtain ⟨rate,close,eqn⟩ := secant hx.1 lt hy.2
    intro eqv
    rw [eqv,sub_self] at eqn
    have h := (mul_eq_zero.mp eqn.symm).resolve_right (sub_pos.mpr lt).ne'
    rw [h,zero_sub,abs_neg] at close
    linarith
  intro x hx hz
  rcases lt_trichotomy x root with lt | eqn | gt
  · exact (distinct hx inside lt (hz.trans zero.symm)).elim
  · exact eqn
  · exact (distinct inside hx gt (zero.trans hz.symm)).elim

theorem uniform_band {Site : Type*} [TopologicalSpace Site] [CompactSpace Site]
    {property : Site × ℝ → Prop} (near : ∀ site, ∀ᶠ pair in 𝓝 (site, (0 : ℝ)), property pair) :
    ∃ size > (0 : ℝ), ∀ site step, |step| ≤ size → property (site,step) := by
  obtain ⟨sites,steps,_,opened,hs,ht,prod⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set Site)) (isCompact_singleton (x := (0:ℝ)))
    (isOpen_interior (s := {pair | property pair})) (by
      rintro ⟨site,step⟩ ⟨_,rfl : step = 0⟩
      exact mem_interior_iff_mem_nhds.mpr (near site))
  obtain ⟨size,pos,ball⟩ := Metric.isOpen_iff.mp opened 0 (ht (mem_singleton _))
  refine ⟨size/2,half_pos pos,fun site step small => interior_subset (prod ⟨hs (mem_univ site),ball ?_⟩)⟩
  simpa only [Metric.mem_ball, Real.dist_eq,sub_zero] using small.trans_lt (half_lt_self pos)

end Cartan.CompactBufferedRayStability
