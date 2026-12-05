import Cartan.Spec.compact_elliptic_solution_branch

open Set Filter Topology Cartan.EllipticContinuation
open scoped ContDiff

namespace Cartan.Proof

private theorem invertible_of_energy
    {Strong Target Energy : Type*}
    [NormedAddCommGroup Strong] [NormedSpace ℝ Strong] [CompleteSpace Strong]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] [CompleteSpace Target]
    [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy]
    {linearization : Strong →L[ℝ] Target} (realization : energyRealization Energy linearization) :
    linearization.IsInvertible := by
  obtain ⟨inclusion, load, shift, hinclusion, hload, hcompact, _, hkernel, hcompat,
    estimate, _, hregular⟩ := realization
  have hres : (1 : ℝ) ∈ resolventSet ℝ shift := by
    rcases hcompact.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with heig | hres
    · obtain ⟨field, hfield, hne⟩ := heig.exists_hasEigenvector
      have heq : shift field = field := by
        simpa using Module.End.mem_eigenspace_iff.mp hfield
      exact (hne (hkernel field (sub_eq_zero.mpr heq.symm))).elim
    · exact hres
  have hweak : Function.Surjective (fun field : Energy => field - shift field) := by
    rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hres
    simpa [Pi.sub_def] using hres.2
  have hinj : Function.Injective linearization := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro field hfield
    have hzero : linearization field = 0 := hfield
    apply hinclusion
    rw [map_zero]
    apply hkernel
    rw [hcompat, hzero, map_zero]
  have hsurj : Function.Surjective linearization := by
    intro rhs
    obtain ⟨weakField, hweakField⟩ := hweak (load rhs)
    obtain ⟨strongField, hstrong, _⟩ := hregular weakField rhs hweakField
    refine ⟨strongField, hload ?_⟩
    rw [← hcompat, hstrong]
    exact hweakField
  exact ⟨ContinuousLinearEquiv.ofBijective linearization
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj), rfl⟩

private theorem local_gate_graph
    {State Strong Target Energy : Type*} [MetricSpace State]
    [NormedAddCommGroup Strong] [NormedSpace ℝ Strong] [CompleteSpace Strong]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] [CompleteSpace Target]
    [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy]
    {solutions : Set (ℝ × State)} {gauge : ℝ × State → ℝ} (hgauge : Continuous gauge)
    {point : ℝ × State} (hpoint : point ∈ closedGate solutions gauge) (hstrict : gauge point < 0)
    (hchart : regularChart Strong Target Energy solutions point) :
    ∃ branch : ℝ → State, branch point.1 = point.2 ∧ ContinuousAt branch point.1 ∧
      (∀ᶠ time in 𝓝 point.1, time ∈ Icc 0 1 → (time, branch time) ∈ closedGate solutions gauge) ∧
      ∃ neighborhood : Set (ℝ × State), IsOpen neighborhood ∧ point ∈ neighborhood ∧
        ∀ other ∈ neighborhood, other ∈ closedGate solutions gauge → other.2 = branch other.1 := by
  obtain ⟨chart, equation, hsource, hdiff, hequation, henergy⟩ := hchart
  have heq : ∀ᶠ other in 𝓝 point, other ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set State) →
      (other ∈ solutions ↔ equation (other.1, chart other.2) = 0) :=
    eventually_nhdsWithin_iff.mp hequation
  have hzero : equation (point.1, chart point.2) = 0 :=
    (heq.self_of_nhds ⟨hpoint.1, mem_univ _⟩).mp hpoint.2.1
  have horder : (1 : ℕ∞ω) ≠ 0 := by norm_num
  have hderiv : fderiv ℝ (fun field => equation (point.1, field)) (chart point.2) =
      fderiv ℝ equation (point.1, chart point.2) ∘L ContinuousLinearMap.inr ℝ ℝ Strong :=
    ((hdiff.hasStrictFDerivAt horder).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right point.1 (chart point.2))).fderiv
  have hinv := invertible_of_energy henergy
  rw [hderiv] at hinv
  let field := hdiff.implicitFunction horder hinv
  have hfield : field point.1 = chart point.2 := hdiff.implicitFunction_apply_self horder hinv
  have hfieldCont : ContinuousAt field point.1 :=
    (hdiff.contDiffAt_implicitFunction horder hinv).continuousAt
  let branch := fun time => chart.symm (field time)
  have htarget := chart.map_source hsource
  have hbranch : branch point.1 = point.2 := by
    dsimp [branch]
    rw [hfield, chart.left_inv hsource]
  have hbranchCont : ContinuousAt branch point.1 :=
    (chart.continuousAt_symm (hfield.symm ▸ htarget)).comp hfieldCont
  have hgraph : Tendsto (fun time => (time, branch time)) (𝓝 point.1) (𝓝 point) := by
    have hcont := (continuousAt_id (x := point.1)).prodMk hbranchCont
    simpa only [id_eq, hbranch, Prod.eta] using hcont.tendsto
  have hforward : Tendsto (fun other : ℝ × State => (other.1, chart other.2)) (𝓝 point)
      (𝓝 (point.1, chart point.2)) :=
    continuousAt_fst.prodMk ((chart.continuousAt hsource).comp continuousAt_snd)
  have htargetNear : ∀ᶠ time in 𝓝 point.1, field time ∈ chart.target :=
    hfieldCont.eventually (hfield.symm ▸ chart.open_target.mem_nhds htarget)
  have hsourceNear : ∀ᶠ other : ℝ × State in 𝓝 point, other.2 ∈ chart.source :=
    continuousAt_snd.eventually (chart.open_source.mem_nhds hsource)
  refine ⟨branch, hbranch, hbranchCont, ?_, ?_⟩
  · filter_upwards [hgraph.eventually heq, htargetNear,
      hdiff.eventually_apply_implicitFunction horder hinv,
      (hgauge.continuousAt.tendsto.comp hgraph).eventually (gt_mem_nhds hstrict)]
      with time htimeEq htimeTarget htimeField htimeGauge htime
    refine ⟨htime, (htimeEq ⟨htime, mem_univ _⟩).mpr ?_, le_of_lt htimeGauge⟩
    change equation (time, chart (chart.symm (field time))) = 0
    rw [chart.right_inv htimeTarget]
    exact htimeField.trans hzero
  · have hunique := hforward.eventually (hdiff.eventually_apply_eq_iff_implicitFunction horder hinv)
    have hnear : ∀ᶠ other in 𝓝 point, other ∈ closedGate solutions gauge →
        other.2 = branch other.1 := by
      filter_upwards [heq, hunique, hsourceNear] with other hotherEq hotherUnique hotherSource hother
      have hsolve := (hotherEq ⟨hother.1, mem_univ _⟩).mp hother.2.1
      have hfieldEq : chart other.2 = field other.1 :=
        (hotherUnique.mp (hsolve.trans hzero.symm)).symm
      exact (chart.left_inv hotherSource).symm.trans (congrArg chart.symm hfieldEq)
    obtain ⟨neighborhood, hneighborhood, hopen, hmem⟩ := eventually_nhds_iff.mp hnear
    exact ⟨neighborhood, hopen, hmem, hneighborhood⟩

theorem compact_elliptic_solution_branch : Cartan.Spec.compact_elliptic_solution_branch := by
  intro State Strong Target Energy _ _ _ _ _ _ _ _ _ _ solutions gauge seed margin
    hgauge hmargin hseed hcompact hcharts
  let gate := closedGate solutions gauge
  let projection : gate → unitInterval := fun point => ⟨point.val.1, point.property.1⟩
  have hcontinuous : Continuous projection :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hlocal := fun point : gate => local_gate_graph hgauge point.property
    ((hcharts point.val point.property).1.trans_lt (neg_lt_zero.mpr hmargin))
    (hcharts point.val point.property).2
  have hopen : IsOpenMap projection := by
    intro region hregion
    obtain ⟨ambient, hambient, rfl⟩ := isOpen_induced_iff.mp hregion
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨point, hpoint, rfl⟩
    obtain ⟨branch, hbranch, hcont, hgate, _⟩ := hlocal point
    have hgraph : Tendsto (fun time => (time, branch time)) (𝓝 point.val.1) (𝓝 point.val) := by
      have hgraphCont := (continuousAt_id (x := point.val.1)).prodMk hcont
      simpa only [id_eq, hbranch, Prod.eta] using hgraphCont.tendsto
    have hnear : ∀ᶠ time in 𝓝 point.val.1, time ∈ Icc (0 : ℝ) 1 →
        time ∈ Subtype.val '' (projection '' (Subtype.val ⁻¹' ambient)) := by
      filter_upwards [hgate, hgraph.eventually (hambient.mem_nhds hpoint)] with time ht ha htime
      exact ⟨⟨time, htime⟩, ⟨⟨(time, branch time), ht htime⟩, ha, rfl⟩, rfl⟩
    have hwithin : Subtype.val '' (projection '' (Subtype.val ⁻¹' ambient)) ∈
        𝓝[Icc (0 : ℝ) 1] point.val.1 := eventually_nhdsWithin_iff.mpr hnear
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      (preimage_coe_mem_nhds_subtype (a := projection point)).mpr hwithin
  have hlocalHomeo : IsLocalHomeomorph projection := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro point
    obtain ⟨branch, _, _, _, neighborhood, hnOpen, hnPoint, hnUnique⟩ := hlocal point
    let region : Set gate := Subtype.val ⁻¹' neighborhood
    have hrOpen : IsOpen region := hnOpen.preimage continuous_subtype_val
    refine ⟨region, hrOpen.mem_nhds hnPoint, .of_continuous_injective_isOpenMap
      (hcontinuous.comp continuous_subtype_val) ?_ (hopen.domRestrict hrOpen)⟩
    intro left right heq
    have htime : left.val.val.1 = right.val.val.1 := congrArg Subtype.val heq
    have hleft := hnUnique left.val.val left.property left.val.property
    have hright := hnUnique right.val.val right.property right.val.property
    exact Subtype.ext (Subtype.ext (Prod.ext htime (hleft.trans ((congrArg branch htime).trans hright.symm))))
  let : CompactSpace gate := isCompact_iff_compactSpace.mp hcompact
  have hcover := isLocalHomeomorph_iff_isCoveringMap.mp hlocalHomeo
  let start : gate := ⟨(0, seed), hseed⟩
  obtain ⟨lift, hlift, hstart⟩ := hcover.exists_path_lifts (ContinuousMap.id unitInterval) start rfl
  refine ⟨fun time => (lift time).val.2, continuous_snd.comp (continuous_subtype_val.comp lift.continuous),
    congrArg (fun point : gate => point.val.2) hstart, ?_⟩
  intro time
  have htime : (lift time).val.1 = (time : ℝ) := congrArg Subtype.val (congrFun hlift time)
  have hmem : ((time : ℝ), (lift time).val.2) ∈ gate := by
    simpa only [← htime, Prod.eta] using (lift time).property
  exact ⟨hmem.2.1, (hcharts _ hmem).1⟩

end Cartan.Proof
