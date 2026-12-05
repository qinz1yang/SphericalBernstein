import Mathlib

noncomputable section

open Set Filter Metric Topology Function
open scoped ContDiff NNReal

namespace Cartan.SheetWindowInverseEstimates

variable {Base Ambient : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Ambient] [NormedSpace ℝ Ambient]

omit [NormedSpace ℝ Base] in
private theorem joint_limit {Target : Type*} [PseudoMetricSpace Target]
    {charts : ℕ → Base → Target} {chart : Base → Target} {domain : Set Base} {base : Base}
    (uniformly : TendstoUniformlyOn charts chart atTop domain) (inside : domain ∈ 𝓝 base)
    (regular : ContinuousAt chart base) :
    Tendsto (fun arg : ℕ × Base => charts arg.1 arg.2) (atTop ×ˢ 𝓝 base) (𝓝 (chart base)) := by
  apply Metric.tendsto_nhds.mpr
  intro eps positive
  have tail := Metric.tendstoUniformlyOn_iff.mp uniformly (eps / 2) (half_pos positive)
  have near := Metric.tendsto_nhds.mp regular.tendsto (eps / 2) (half_pos positive)
  filter_upwards [tendsto_fst.eventually tail, tendsto_snd.eventually (near.and inside)] with arg hi hz
  exact (dist_triangle _ (chart arg.2) _).trans_lt (by
    rw [dist_comm (charts arg.1 arg.2)]; linarith [hi arg.2 hz.2, hz.1])

theorem joint_jets {charts : ℕ → Base → Ambient} {chart : Base → Ambient} {domain : Set Base} {base : Base}
    (uniformly : ∀ order : ℕ, TendstoUniformlyOn (fun index => iteratedFDeriv ℝ order (charts index))
      (iteratedFDeriv ℝ order chart) atTop domain) (inside : domain ∈ 𝓝 base)
    (regular : ContDiffAt ℝ ∞ chart base) :
    Tendsto (fun arg : ℕ × Base => charts arg.1 arg.2) (atTop ×ˢ 𝓝 base) (𝓝 (chart base)) ∧
    Tendsto (fun arg : ℕ × Base => fderiv ℝ (charts arg.1) arg.2) (atTop ×ˢ 𝓝 base)
      (𝓝 (fderiv ℝ chart base)) := by
  have uncurryZero (field : Base → Ambient) :
      continuousMultilinearCurryFin0 ℝ Base Ambient ∘ iteratedFDeriv ℝ 0 field = field := by
    funext arg
    simp only [iteratedFDeriv_zero_eq_comp, comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have uncurryOne (field : Base → Ambient) :
      continuousMultilinearCurryFin1 ℝ Base Ambient ∘ iteratedFDeriv ℝ 1 field = fderiv ℝ field := by
    funext arg
    ext vector
    simp [continuousMultilinearCurryFin1, comp_apply]
  constructor
  · apply joint_limit _ inside regular.continuousAt
    simpa only [uncurryZero] using
      (continuousMultilinearCurryFin0 ℝ Base Ambient).isometry.uniformContinuous.comp_tendstoUniformlyOn (uniformly 0)
  · apply joint_limit (charts := fun index => fderiv ℝ (charts index)) _ inside (regular.continuousAt_fderiv (by simp))
    simpa only [uncurryOne] using
      (continuousMultilinearCurryFin1 ℝ Base Ambient).isometry.uniformContinuous.comp_tendstoUniformlyOn (uniformly 1)

theorem projected_derivative {charts : ℕ → Base → Ambient} {chart : Base → Ambient} {base : Base}
    {project : Ambient → Base} (reg : ContDiff ℝ ∞ project) (smooth : ContDiffAt ℝ ∞ chart base)
    (valueLimit : Tendsto (fun arg : ℕ × Base => charts arg.1 arg.2) (atTop ×ˢ 𝓝 base) (𝓝 (chart base)))
    (derivLimit : Tendsto (fun arg : ℕ × Base => fderiv ℝ (charts arg.1) arg.2) (atTop ×ˢ 𝓝 base)
      (𝓝 (fderiv ℝ chart base)))
    (late : ∀ᶠ arg : ℕ × Base in atTop ×ˢ 𝓝 base, ContDiffAt ℝ ∞ (charts arg.1) arg.2)
    (reads : project ∘ chart =ᶠ[𝓝 base] id) :
    Tendsto (fun arg : ℕ × Base => fderiv ℝ (project ∘ charts arg.1) arg.2)
      (atTop ×ˢ 𝓝 base) (𝓝 (ContinuousLinearMap.id ℝ Base)) := by
  have outer := (reg.contDiffAt.continuousAt_fderiv (by simp)).tendsto.comp valueLimit
  have pair := outer.prodMk_nhds derivLimit
  have compose : Continuous (fun arg : (Ambient →L[ℝ] Base) × (Base →L[ℝ] Ambient) => arg.1.comp arg.2) :=
    continuous_fst.clm_comp continuous_snd
  have chain := (compose.tendsto _).comp pair
  have eqId := reads.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (reg.differentiable (by simp) _) (smooth.differentiableAt (by simp)), fderiv_id] at eqId
  rw [← eqId]
  apply chain.congr'
  filter_upwards [late] with arg hc
  exact (fderiv_comp _ (reg.differentiable (by simp) _) (hc.differentiableAt (by simp))).symm

theorem local_inverses [CompleteSpace Base] [Nontrivial Base] {maps : ℕ → Base → Base}
    {base : Base} {condition : ℕ → Base → Prop}
    (valueLimit : Tendsto (fun index => maps index base) atTop (𝓝 base))
    (derivLimit : Tendsto (fun arg : ℕ × Base => fderiv ℝ (maps arg.1) arg.2)
      (atTop ×ˢ 𝓝 base) (𝓝 (ContinuousLinearMap.id ℝ Base)))
    (late : ∀ᶠ arg : ℕ × Base in atTop ×ˢ 𝓝 base, ContDiffAt ℝ ∞ (maps arg.1) arg.2 ∧ condition arg.1 arg.2) :
    ∃ radius > 0, ∃ inner > 0, ∀ᶠ index in atTop, ∃ chart : OpenPartialHomeomorph Base Base,
      (chart : Base → Base) = maps index ∧ chart.source = ball base radius ∧
      ball base inner ⊆ chart.target ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      ∀ arg ∈ chart.source, condition index arg := by
  let identity := ContinuousLinearEquiv.refl ℝ Base
  have half : (1 / 2 : ℝ≥0) < ‖(identity.symm : Base →L[ℝ] Base)‖₊⁻¹ := by
    change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ Base‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id]; norm_num
  have close := derivLimit.eventually (ball_mem_nhds (ContinuousLinearMap.id ℝ Base) (by norm_num : (0 : ℝ) < 1/2))
  have equivs := derivLimit.eventually identity.nhds
  obtain ⟨goodIndex, tail, goodBase, near, fits⟩ := eventually_prod_iff.mp ((late.and close).and equivs)
  obtain ⟨radius, positive, contained⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨radius, positive, radius / 8, by positivity, ?_⟩
  filter_upwards [tail, valueLimit.eventually (ball_mem_nhds base (show 0 < radius / 8 by positivity))] with index hi center
  have conditions (arg : Base) (ha : arg ∈ ball base radius) := fits hi (contained ha)
  have approx : ApproximatesLinearOn (maps index) (identity : Base →L[ℝ] Base) (ball base radius) (1 / 2) := by
    intro left hl right hr
    exact (convex_ball base radius).norm_image_sub_le_of_norm_fderiv_le'
      (fun arg ha => (conditions arg ha).1.1.1.differentiableAt (by simp))
      (fun arg ha => (show ‖fderiv ℝ (maps index) arg - ContinuousLinearMap.id ℝ Base‖ < 1 / 2 from
        (mem_ball_iff_norm.mp (conditions arg ha).1.2)).le) hr hl
  let chart := approx.toOpenPartialHomeomorph (maps index) (ball base radius) (.inr half) isOpen_ball
  refine ⟨chart, rfl, rfl, ?_, ?_, fun arg ha => (conditions arg ha).1.1.2⟩
  · have covers := approx.closedBall_subset_target (.inr half) isOpen_ball (half_pos positive).le
        (closedBall_subset_ball (half_lt_self positive) : closedBall base (radius / 2) ⊆ ball base radius)
    have normId : ‖(identity.symm : Base →L[ℝ] Base)‖₊ = 1 := ContinuousLinearMap.nnnorm_id
    intro point hp
    apply covers
    rw [mem_closedBall, normId, inv_one]
    norm_num only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
    linarith [dist_triangle point base (maps index base), mem_ball.mp hp, mem_ball.mp center,
      dist_comm base (maps index base)]
  · intro arg ha
    have data := conditions _ (chart.map_target ha)
    obtain ⟨linear, equal⟩ := data.2
    apply ContDiffAt.contDiffWithinAt
    apply chart.contDiffAt_symm ha (f₀' := linear)
    · change HasFDerivAt (maps index) (linear : Base →L[ℝ] Base) (chart.symm arg)
      rw [equal]
      exact (data.1.1.1.differentiableAt (by simp)).hasFDerivAt
    · exact data.1.1.1

end Cartan.SheetWindowInverseEstimates
