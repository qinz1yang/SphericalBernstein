import Cartan.Spec.cartan_even_radial_extension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval Asymptotics
open ContinuousLinearMap (fst snd inl inr)

namespace Cartan.Proof

private theorem unit_integral_derivative
    {Domain Target : Type} [NormedAddCommGroup Domain] [NormedSpace ℝ Domain]
    [ProperSpace Domain] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    [CompleteSpace Target] {field : Domain × ℝ → Target} (smooth : ContDiff ℝ ∞ field)
    (point : Domain) :
    HasFDerivAt (fun point => ∫ time in (0 : ℝ)..1, field (point, time))
      (∫ time in (0 : ℝ)..1, (fderiv ℝ field (point, time)).comp (inl ℝ Domain ℝ)) point := by
      have hcontinuous : Continuous (fun pair : Domain × ℝ =>
          (fderiv ℝ field pair).comp (inl ℝ Domain ℝ)) :=
        ((contDiff_infty_iff_fderiv.mp smooth).2.clm_comp contDiff_const).continuous
      obtain ⟨bound, hbound⟩ := ((isCompact_closedBall point 1).prod
        (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).exists_bound_of_continuousOn
          (f := fun pair : Domain × ℝ => (fderiv ℝ field pair).comp (inl ℝ Domain ℝ))
          hcontinuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (𝕜 := ℝ) (μ := volume) (s := Metric.closedBall point 1) (bound := fun _ => bound)
        (F := fun base time => field (base, time))
        (F' := fun base time => (fderiv ℝ field (base, time)).comp (inl ℝ Domain ℝ))
        (Metric.closedBall_mem_nhds point zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun base =>
          (smooth.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (smooth.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact (hcontinuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun time ht base hb => hbound (base, time) ⟨hb, ?_⟩
        rw [uIoc_of_le zero_le_one] at ht
        exact ⟨ht.1.le, ht.2⟩
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun time _ base _ => ?_
        simpa only [Function.comp_def] using
          ((smooth.differentiable (by simp) (base, time)).hasFDerivAt).comp base
            (hasFDerivAt_prodMk_left base time)

private theorem smooth_unit_integral
    {Domain Target : Type} [NormedAddCommGroup Domain] [NormedSpace ℝ Domain]
    [ProperSpace Domain] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    [CompleteSpace Target] {field : Domain × ℝ → Target} (smooth : ContDiff ℝ ∞ field) :
    ContDiff ℝ ∞ (fun point => ∫ time in (0 : ℝ)..1, field (point, time)) := by
  apply contDiff_infty.mpr
  intro order
  induction order generalizing Target with
  | zero =>
    have hd : Differentiable ℝ (fun point => ∫ time in (0 : ℝ)..1, field (point, time)) :=
      fun point => (unit_integral_derivative smooth point).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ order ih =>
    have hdiff : Differentiable ℝ (fun point => ∫ time in (0 : ℝ)..1, field (point, time)) :=
      fun point => (unit_integral_derivative smooth point).differentiableAt
    have heq := funext fun point => (unit_integral_derivative smooth point).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, heq]
    exact ⟨hdiff, by simp, ih ((contDiff_infty_iff_fderiv.mp smooth).2.clm_comp contDiff_const)⟩

section Radial

variable {Base Target Axial : Type} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  [NormedAddCommGroup Axial] [InnerProductSpace ℝ Axial]

private def radialPartial (field : ℝ × Base → Target) (point : ℝ × Base) : Target :=
  fderiv ℝ field point (1, 0)

private theorem radialPartial_smooth {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field) :
    ContDiff ℝ ∞ (radialPartial field) :=
  (contDiff_infty_iff_fderiv.mp smooth).2.clm_apply contDiff_const

private theorem radialPartial_line {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (radius : ℝ) (base : Base) :
    HasDerivAt (fun time : ℝ => field (time, base)) (radialPartial field (radius, base)) radius := by
  simpa [radialPartial, Function.comp_def] using (((smooth.differentiable (by simp) (radius, base)).hasFDerivAt).comp
    radius (hasFDerivAt_prodMk_left radius base)).hasDerivAt

private theorem radialPartial_parity {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (sign : ℝ) (parity : ∀ radius base, field (-radius, base) = sign • field (radius, base))
    (radius : ℝ) (base : Base) :
    radialPartial field (-radius, base) = (-sign) • radialPartial field (radius, base) := by
  have hneg : HasDerivAt (fun time : ℝ => field (-time, base))
      ((-1 : ℝ) • radialPartial field (-radius, base)) radius := by
    simpa only [Function.comp_def] using (radialPartial_line smooth (-radius) base).scomp radius
      (hasDerivAt_neg' (x := radius))
  have hsign := (radialPartial_line smooth radius base).const_smul sign
  have heq : (fun time : ℝ => field (-time, base)) =
      (fun time : ℝ => sign • field (time, base)) := funext fun time => parity time base
  rw [heq] at hneg
  have h := hneg.unique hsign
  rw [neg_one_smul] at h
  rw [neg_smul, ← h, neg_neg]

private theorem radialPartial_zero {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (even : ∀ radius base, field (-radius, base) = field (radius, base)) (base : Base) :
    radialPartial field (0, base) = 0 := by
  have h := radialPartial_parity smooth 1 (fun radius base => by simp [even radius base]) 0 base
  simp only [neg_zero, neg_one_smul] at h
  have hz : (2 : ℝ) • radialPartial field (0, base) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h.symm
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private def radialQuotient (field : ℝ × Base → Target) (point : ℝ × Base) : Target :=
  ∫ time in (0 : ℝ)..1, radialPartial (radialPartial field) (time * point.1, point.2)

private theorem radialQuotient_smooth [ProperSpace Base] [CompleteSpace Target]
    {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field) :
    ContDiff ℝ ∞ (radialQuotient field) := by
  refine smooth_unit_integral (field := fun pair : (ℝ × Base) × ℝ =>
    radialPartial (radialPartial field) (pair.2 * pair.1.1, pair.1.2)) ?_
  exact (radialPartial_smooth (radialPartial_smooth smooth)).comp
    ((contDiff_snd.mul (contDiff_fst.fst)).prodMk (contDiff_fst.snd))

private theorem radialQuotient_even {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (even : ∀ radius base, field (-radius, base) = field (radius, base)) (radius : ℝ) (base : Base) :
    radialQuotient field (-radius, base) = radialQuotient field (radius, base) := by
  unfold radialQuotient
  apply intervalIntegral.integral_congr
  intro time _
  change radialPartial (radialPartial field) (time * -radius, base) = _
  rw [mul_neg, radialPartial_parity (radialPartial_smooth smooth) (-1)
    (radialPartial_parity smooth 1 (fun radius base => by simp [even radius base]))]
  simp

private theorem radialPartial_eq [CompleteSpace Target]
    {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (even : ∀ radius base, field (-radius, base) = field (radius, base)) (radius : ℝ) (base : Base) :
    radialPartial field (radius, base) = radius • radialQuotient field (radius, base) := by
  have h (time : ℝ) : HasDerivAt (fun time => radialPartial field (time * radius, base))
      (radius • radialPartial (radialPartial field) (time * radius, base)) time := by
    have hline : HasDerivAt (fun value : ℝ => value * radius) radius time := by
      simpa using (hasDerivAt_id time).mul_const radius
    simpa [Function.comp_def] using
      (radialPartial_line (radialPartial_smooth smooth) (time * radius) base).scomp time hline
  have hc : Continuous (fun time : ℝ =>
      radius • radialPartial (radialPartial field) (time * radius, base)) :=
    continuous_const.smul ((radialPartial_smooth (radialPartial_smooth smooth)).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun time _ => h time)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hFTC
  simpa [radialQuotient, radialPartial_zero smooth even] using hFTC.symm

private def basePartial (field : ℝ × Base → Target) (point : ℝ × Base) : Base →L[ℝ] Target :=
  (fderiv ℝ field point).comp (inr ℝ ℝ Base)

private theorem basePartial_even {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (even : ∀ radius base, field (-radius, base) = field (radius, base)) (radius : ℝ) (base : Base) :
    basePartial field (-radius, base) = basePartial field (radius, base) := by
  have slice (value : ℝ) : HasFDerivAt (fun param => field (value, param))
      (basePartial field (value, base)) base := by
    simpa only [basePartial, Function.comp_def] using
      ((smooth.differentiable (by simp) (value, base)).hasFDerivAt).comp base
        (hasFDerivAt_prodMk_right value base)
  have hneg := slice (-radius)
  simp only [even] at hneg
  exact hneg.unique (slice radius)

private theorem radial_norm_derivative (point : Axial) (nonzero : point ≠ 0) :
    HasFDerivAt (fun vector : Axial => ‖vector‖) (‖point‖⁻¹ • innerSL ℝ point) point := by
  have hn : ‖point‖ ≠ 0 := norm_ne_zero_iff.mpr nonzero
  have h := (hasStrictFDerivAt_norm_sq point).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  rw [two_nsmul, ← two_smul ℝ] at h
  rw [smul_smul, show (1 / (2 * ‖point‖) : ℝ) * 2 = ‖point‖⁻¹ by field_simp] at h
  exact h

private theorem radialLift_derivative [CompleteSpace Target]
    {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (even : ∀ radius base, field (-radius, base) = field (radius, base)) (point : Axial × Base) :
    HasFDerivAt (fun pair : Axial × Base => field (‖pair.1‖, pair.2))
      (((innerSL ℝ point.1).comp (fst ℝ Axial Base)).smulRight
          (radialQuotient field (‖point.1‖, point.2)) +
        (basePartial field (‖point.1‖, point.2)).comp (snd ℝ Axial Base)) point := by
  rcases point with ⟨axial, base⟩
  by_cases ha : axial = 0
  · subst axial
    let transfer : Axial × Base → ℝ × Base := fun inc => (‖inc.1‖, inc.2)
    have ht : Tendsto transfer (𝓝 0) (𝓝 0) := by
      have hc : Continuous transfer := continuous_fst.norm.prodMk continuous_snd
      have hzero : transfer 0 = 0 := by simp [transfer]
      rw [← hzero]
      exact (hc.continuousAt (x := (0 : Axial × Base))).tendsto
    have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp
      ((smooth.differentiable (by simp) (0, base)).hasFDerivAt)
    have hb : transfer =O[𝓝 0] (fun inc : Axial × Base => inc) :=
      Asymptotics.isBigO_of_le _ fun inc => by simp [transfer, Prod.norm_def]
    have hcomp := (h.comp_tendsto ht).trans_isBigO hb
    have hzero : ∀ radius : ℝ, fderiv ℝ field (0, base) (radius, 0) = 0 := by
      intro radius
      have heq : (radius, (0 : Base)) = radius • ((1 : ℝ), (0 : Base)) := by simp
      rw [heq, map_smul, ← radialPartial, radialPartial_zero smooth even, smul_zero]
    have hsplit (inc : Axial × Base) : fderiv ℝ field (0, base) (transfer inc) =
        fderiv ℝ field (0, base) (0, inc.2) := by
      have : transfer inc = (‖inc.1‖, 0) + (0, inc.2) := by simp [transfer]
      rw [this, map_add, hzero, zero_add]
    apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    simpa [Function.comp_def, hsplit, transfer, basePartial] using hcomp
  · have hn : ‖axial‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hnorm := (radial_norm_derivative axial ha).comp (axial, base)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (axial, base)))
    have hpair := hnorm.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (axial, base)))
    have h := ((smooth.differentiable (by simp) (‖axial‖, base)).hasFDerivAt).comp
      (axial, base) hpair
    simp only [Function.comp_def] at h
    convert h using 1
    apply ContinuousLinearMap.ext
    intro inc
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, basePartial]
    change innerSL ℝ axial inc.1 • radialQuotient field (‖axial‖, base) +
      fderiv ℝ field (‖axial‖, base) (0, inc.2) =
      fderiv ℝ field (‖axial‖, base) (‖axial‖⁻¹ * innerSL ℝ axial inc.1, inc.2)
    rw [show ((‖axial‖⁻¹ * innerSL ℝ axial inc.1), inc.2) =
      (‖axial‖⁻¹ * innerSL ℝ axial inc.1) • ((1 : ℝ), (0 : Base)) + (0, inc.2) by simp]
    rw [map_add, map_smul, ← radialPartial, radialPartial_eq smooth even, smul_smul]
    congr 2
    field_simp

private theorem smooth_radialLift [ProperSpace Base] [CompleteSpace Target]
    {field : ℝ × Base → Target} (smooth : ContDiff ℝ ∞ field)
    (even : ∀ radius base, field (-radius, base) = field (radius, base)) :
    ContDiff ℝ ∞ (fun point : Axial × Base => field (‖point.1‖, point.2)) := by
  apply contDiff_infty.mpr
  intro order
  induction order generalizing Target with
  | zero =>
    exact contDiff_zero.mpr (smooth.continuous.comp (continuous_fst.norm.prodMk continuous_snd))
  | succ order ih =>
    have hdiff : Differentiable ℝ (fun point : Axial × Base => field (‖point.1‖, point.2)) :=
      fun point => (radialLift_derivative smooth even point).differentiableAt
    have heq := funext fun point : Axial × Base => (radialLift_derivative smooth even point).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, heq]
    refine ⟨hdiff, by simp, ?_⟩
    apply ContDiff.add
    · exact (((innerSL ℝ (E := Axial)).contDiff.comp contDiff_fst).clm_comp contDiff_const).smulRight
        (ih (radialQuotient_smooth smooth) (radialQuotient_even smooth even))
    · have hbase : ContDiff ℝ ∞ (basePartial field) :=
        (contDiff_infty_iff_fderiv.mp smooth).2.clm_comp contDiff_const
      exact (ih hbase (basePartial_even smooth even)).clm_comp contDiff_const

end Radial

theorem cartan_even_radial_extension : Cartan.Spec.cartan_even_radial_extension := by
  intro dim _ aux field smooth even
  exact smooth_radialLift smooth even

end Cartan.Proof
