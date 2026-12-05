import Cartan.Spec.binding_monotone_collar_roots
import Cartan.Lib.FoldedSheetOrbitLocalization
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open FoldedBindingCollar SharpContinuation BindingDiskAngularInversion

private theorem collarRoot_axis {equation : Equation} {curve : ℝ → ℝ × ℝ}
    {height : ℝ → ℝ} {point rate : ℝ} {velocity : ℝ × ℝ}
    (curveDiff : HasDerivAt curve velocity point)
    (heightDiff : DifferentiableAt ℝ height point)
    (equationDiff : DifferentiableAt ℝ equation (curve point, height point))
    (vertical : HasDerivAt (fun value => equation (curve point, value)) rate (height point))
    (zero : (fun value => equation (curve value, height value)) =ᶠ[𝓝 point] fun _ => 0)
    (rateNe : rate ≠ 0) :
    deriv height point = (-rate⁻¹) * deriv (fun value => equation (curve value, height point)) point := by
  let linear := fderiv ℝ equation (curve point, height point)
  have total := equationDiff.hasFDerivAt.comp_hasDerivAt point
    (curveDiff.prodMk heightDiff.hasDerivAt)
  have fixed := equationDiff.hasFDerivAt.comp_hasDerivAt point
    (curveDiff.prodMk (hasDerivAt_const point (height point)))
  have vert := equationDiff.hasFDerivAt.comp_hasDerivAt (height point)
    ((hasDerivAt_const (height point) (curve point)).prodMk (hasDerivAt_id (height point)))
  have vertValue : linear (0, 1) = rate := vert.unique vertical
  have totalValue : linear (velocity, deriv height point) = 0 :=
    total.unique ((hasDerivAt_const point (0 : ℝ)).congr_of_eventuallyEq zero)
  have fixedValue : deriv (fun value => equation (curve value, height point)) point =
      linear (velocity, 0) := fixed.deriv
  have split : (velocity, deriv height point) =
      (velocity, 0) + deriv height point • ((0, 1) : (ℝ × ℝ) × ℝ) := by simp
  rw [split, map_add, map_smul, vertValue, smul_eq_mul] at totalValue
  rw [fixedValue]
  field_simp
  linarith

theorem binding_monotone_collar_roots : Cartan.Spec.binding_monotone_collar_roots := by
  classical
  intro param sectionMap width equation paramPos _ bounds
  let height : ℝ := 1 / 2 ^ 23
  let closedSites := sites param width labels
  let openSites := sites param width (Ioo (0 : ℝ) (Real.pi / 6))
  have heightPos : 0 < height := by dsimp [height]; positivity
  have window : heightWindow = Icc (-height) height := rfl
  have fiber : ∀ site ∈ closedSites, ContinuousOn (fun amp => equation (site, amp)) heightWindow :=
    fun site hs => bounds.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ha => ⟨hs, ha⟩)
  have mono : ∀ site ∈ closedSites, StrictMonoOn (fun amp => equation (site, amp)) heightWindow := by
    intro site hs
    apply strictMonoOn_of_deriv_pos (by rw [window]; exact convex_Icc ..) (fiber site hs)
    intro amp ha
    obtain ⟨rate, hd, hb⟩ := bounds.transverse site hs amp (interior_subset ha)
    rw [hd.deriv]
    linarith
  have existsRoot : ∀ site ∈ closedSites, ∃ amp ∈ Ioo (-height) height, equation (site, amp) = 0 := by
    intro site hs
    obtain ⟨negative, positive⟩ := bounds.bracket site hs
    change equation (site, -height) < 0 at negative
    change 0 < equation (site, height) at positive
    have image := intermediate_value_Icc (show -height ≤ height by linarith)
      (show ContinuousOn (fun amp => equation (site, amp)) (Icc (-height) height) by
        rw [← window]; exact fiber site hs)
    obtain ⟨amp, ham, hz⟩ := image (show (0 : ℝ) ∈ Icc (equation (site, -height))
      (equation (site, height)) from ⟨negative.le, positive.le⟩)
    change equation (site, amp) = 0 at hz
    refine ⟨amp, ⟨lt_of_le_of_ne ham.1 ?_, lt_of_le_of_ne ham.2 ?_⟩, hz⟩
    · intro same
      rw [same, hz] at negative
      exact (lt_irrefl _ negative)
    · intro same
      rw [← same, hz] at positive
      exact (lt_irrefl _ positive)
  let root : ℝ × ℝ → ℝ := fun site => if hs : site ∈ closedSites then
    (existsRoot site hs).choose else 0
  have rootData : ∀ site ∈ closedSites, root site ∈ Ioo (-height) height ∧ equation (site, root site) = 0 := by
    intro site hs
    simpa only [root, dite_eq_left hs] using (existsRoot site hs).choose_spec
  have rootMem : ∀ site ∈ closedSites, root site ∈ heightWindow := by
    intro site hs
    rw [window]
    exact Ioo_subset_Icc_self (rootData site hs).1
  have unique : ∀ site ∈ closedSites, ∀ amp ∈ heightWindow, equation (site, amp) = 0 → amp = root site := by
    intro site hs amp ha hz
    exact (mono site hs).injOn ha (rootMem site hs) (hz.trans (rootData site hs).2.symm)
  have continuousRoot : ContinuousOn root closedSites := by
    let lifted : closedSites → heightWindow := fun site => ⟨root site, rootMem site site.property⟩
    let evaluate : closedSites × heightWindow → ℝ := fun pair => equation (pair.1, pair.2)
    have evaluateCont : Continuous evaluate :=
      bounds.continuous.comp_continuous
        (continuous_subtype_val.comp continuous_fst |>.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun pair => ⟨pair.1.property, pair.2.property⟩)
    let : CompactSpace heightWindow := isCompact_iff_compactSpace.mp (window.symm ▸ isCompact_Icc)
    have graphEq : lifted.graph = {pair | evaluate pair = 0} := by
      ext pair
      change lifted pair.1 = pair.2 ↔ evaluate pair = 0
      constructor
      · intro he
        have eqVal := congrArg Subtype.val he
        change root pair.1.val = pair.2.val at eqVal
        change equation (pair.1.val, pair.2.val) = 0
        rw [← eqVal]
        exact (rootData pair.1.val pair.1.property).2
      · intro he
        exact Subtype.ext (unique pair.1.val pair.1.property pair.2.val pair.2.property he).symm
    have liftedCont : Continuous lifted := continuous_of_isClosed_graph (graphEq ▸ isClosed_eq evaluateCont continuous_const)
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp liftedCont)
  have openSub : openSites ⊆ closedSites := by
    intro site hs
    refine ⟨hs.1, ?_⟩
    exact ⟨by linarith [hs.2.1, Real.pi_pos], hs.2.2.le⟩
  have openOpen : IsOpen openSites :=
    (isOpen_Iio.preimage (FoldedSheetOrbitLocalization.radius_continuous paramPos)).prod isOpen_Ioo
  have smoothRoot : ∀ site ∈ openSites, ContDiffAt ℝ Round.smoothOrder root site := by
    intro site hs
    have hc := openSub hs
    have reg := bounds.smooth site hs (root site) (rootMem site hc)
    obtain ⟨rate, vertical, rateLower⟩ := bounds.transverse site hc (root site) (rootMem site hc)
    let partialMap := fderiv ℝ equation (site, root site) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
    have orderNe : Round.smoothOrder ≠ 0 := by decide
    have partialDiff : HasFDerivAt (fun amp => equation (site, amp)) partialMap (root site) :=
      (reg.differentiableAt orderNe).hasFDerivAt.comp (root site) (hasFDerivAt_prodMk_right site (root site))
    have rateNe : rate ≠ 0 := by linarith
    have inv : partialMap.IsInvertible := ⟨_, (vertical.hasFDerivAt_equiv rateNe).unique partialDiff⟩
    let branch := reg.implicitFunction orderNe inv
    have smoothBranch : ContDiffAt ℝ Round.smoothOrder branch site := reg.contDiffAt_implicitFunction orderNe inv
    have base : branch site = root site := reg.implicitFunction_apply_self orderNe inv
    apply smoothBranch.congr_of_eventuallyEq
    filter_upwards [openOpen.mem_nhds hs, reg.eventually_apply_implicitFunction orderNe inv,
      smoothBranch.continuousAt.eventually_mem (Ioo_mem_nhds (base.symm ▸ (rootData site hc).1.1)
        (base.symm ▸ (rootData site hc).1.2))] with nearby hn he hb
    exact (unique nearby (openSub hn) (branch nearby) (window.symm ▸ Ioo_subset_Icc_self hb)
      (he.trans (rootData site hc).2)).symm
  let angle : Field ℝ := fun logq label => root (logq, label)
  have uncurryAngle : Function.uncurry angle = root := by ext site; rfl
  refine ⟨angle, ?_⟩
  constructor
  · rw [uncurryAngle]; exact fun site hs => (rootData site hs).2
  · rw [uncurryAngle]; exact continuousRoot
  · rw [uncurryAngle]; exact fun site hs => (smoothRoot site hs).contDiffWithinAt
  · intro logq label radial labelMem
    have hs : (logq, label) ∈ closedSites := ⟨radial, labelMem⟩
    have hr : (logq, -label) ∈ closedSites := ⟨radial, ⟨by linarith [labelMem.2], by linarith [labelMem.1]⟩⟩
    have hm := rootMem (logq, label) hs
    rw [window] at hm
    have negMem : -root (logq, label) ∈ heightWindow := by
      rw [window]; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    exact (unique _ hr _ negMem ((bounds.reflected _ hs _ (rootMem _ hs)).trans
      (by rw [(rootData _ hs).2, neg_zero]))).symm
  · intro logq label radial labelMem
    exact abs_le.mpr (rootMem (logq, label) ⟨radial, labelMem⟩)
  · intro logq label radial labelMem
    let site : ℝ × ℝ := (logq, label)
    have hs : site ∈ openSites := ⟨radial, labelMem⟩
    have hc := openSub hs
    let amp := root site
    let fixed : Field ℝ := fun time angular => equation ((time, angular), amp)
    have hAmp := rootMem site hc
    obtain ⟨rate, vertical, rateLower⟩ := bounds.transverse site hc amp hAmp
    have ratePos : 0 < rate := by linarith
    have orderNe : Round.smoothOrder ≠ 0 := by decide
    have eqDiff := (bounds.smooth site hs amp hAmp).differentiableAt orderNe
    have rootDiff := (smoothRoot site hs).differentiableAt orderNe
    have localZero : (fun nearby : ℝ × ℝ => equation (nearby, root nearby)) =ᶠ[𝓝 site] fun _ => 0 :=
      Filter.Eventually.mono (openOpen.mem_nhds hs) fun nearby hn => (rootData nearby (openSub hn)).2
    have axis (curve : ℝ → ℝ × ℝ) (point : ℝ) (velocity : ℝ × ℝ)
        (base : curve point = site) (hd : HasDerivAt curve velocity point) :
        deriv (root ∘ curve) point = (-rate⁻¹) * deriv (fun value => equation (curve value, amp)) point := by
      have near := hd.continuousAt.tendsto
      rw [base] at near
      have hz := near.eventually localZero
      have atCurve : DifferentiableAt ℝ root (curve point) := base.symm ▸ rootDiff
      have hdRoot := atCurve.comp point hd.differentiableAt
      have eqAtCurve : DifferentiableAt ℝ equation (curve point, (root ∘ curve) point) := by
        simpa only [Function.comp_apply, base] using eqDiff
      have vertAtCurve : HasDerivAt (fun value => equation (curve point, value)) rate
          ((root ∘ curve) point) := by
        simpa only [Function.comp_apply, base] using vertical
      simpa only [Function.comp_apply, base] using
        collarRoot_axis hd hdRoot eqAtCurve vertAtCurve hz ratePos.ne'
    have time : derivAxis 0 angle logq label = (-rate⁻¹) * derivAxis 0 fixed logq label := by
      simpa [derivAxis, angle, fixed, Function.comp_def] using axis (fun time => (time, label)) logq (1, 0) rfl
        ((hasDerivAt_id logq).prodMk (hasDerivAt_const logq label))
    have angular : derivAxis 1 angle logq label = (-rate⁻¹) * derivAxis 1 fixed logq label := by
      simpa [derivAxis, angle, fixed, Function.comp_def] using axis (fun angular => (logq, angular)) label (0, 1) rfl
        ((hasDerivAt_const label logq).prodMk (hasDerivAt_id label))
    have scale : slopeSq param sectionMap angle logq label =
        (-rate⁻¹) ^ 2 * slopeSq param sectionMap fixed logq label := by
      unfold slopeSq
      simp only [time, angular]
      ring
    have bound := bounds.slope site hs amp hAmp
    change √(slopeSq param sectionMap fixed logq label) ≤ _ at bound
    have invBound : rate⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ ratePos]
      linarith
    rw [scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr ratePos)]
    calc
      rate⁻¹ * √(slopeSq param sectionMap fixed logq label) ≤ 2 * (1 / 240000) :=
        mul_le_mul invBound bound (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 / 120000 := by norm_num

end Cartan.Proof
