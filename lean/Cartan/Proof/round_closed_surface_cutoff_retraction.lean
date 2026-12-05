import Cartan.Spec.round_closed_surface_cutoff_retraction
import Cartan.Lib.NormalTubeInverse

noncomputable section

open Set Filter Topology Metric Function
open scoped ContDiff

namespace Cartan.Proof

open Round

private theorem patch_collapse {dim ambient : ℕ} {surface : Set (Space ambient)}
    {point : Space ambient} {patch : Patch dim ambient} (hp : patch.At surface point) :
    ∃ (collapse : Space ambient → Space ambient) (region : Set (Space ambient)),
      ContDiff ℝ ∞ collapse ∧ IsOpen region ∧ point ∈ region ∧
      MapsTo collapse region surface ∧ ∀ target ∈ surface, collapse target = target := by
  obtain ⟨rfl, domain, hbase, hdomain, hsmooth, hinjective, hembed, neighborhood, hopen, himage⟩ := hp
  obtain ⟨left, hleft⟩ := (fderiv ℝ patch.chart patch.base).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hinjective _ hbase))
  let proj := left.toContinuousLinearMap
  let flatten := proj ∘ patch.chart
  have hflatten : ContDiffOn ℝ ∞ flatten domain := proj.contDiff.comp_contDiffOn hsmooth
  have hderiv : HasFDerivAt flatten (ContinuousLinearEquiv.refl ℝ (Space dim) :
      Space dim →L[ℝ] Space dim) patch.base := by
    have hchart := (hsmooth.contDiffAt (hdomain.mem_nhds hbase)).differentiableAt (by simp)
    convert proj.hasFDerivAt.comp patch.base hchart.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro vec
    exact (LinearMap.congr_fun hleft vec).symm
  obtain ⟨small, hsmall, hbaseSmall, hsub, _, hopenImage, inv, hinv, hInvSmooth⟩ :=
    NormalTube.exists_open_inverse hdomain hflatten hbase
      (ContinuousLinearEquiv.refl ℝ (Space dim)) hderiv
  let center := patch.chart patch.base
  let retract := patch.chart ∘ inv ∘ proj
  let window := proj ⁻¹' (flatten '' small)
  have hwindow : IsOpen window := (hopenImage small Subset.rfl hsmall).preimage proj.continuous
  have hcenter : center ∈ window := mem_image_of_mem flatten hbaseSmall
  have hRetract : ContDiffOn ℝ ∞ retract window := by
    refine hsmooth.comp (hInvSmooth.comp proj.contDiff.contDiffOn (fun _ ht => ht)) ?_
    intro target ht
    obtain ⟨base, hbase', heq⟩ := (show proj target ∈ flatten '' small from ht)
    change inv (proj target) ∈ domain
    rw [← heq, hinv base hbase']
    exact hsub hbase'
  have hmap : MapsTo retract window surface := by
    intro target ht
    obtain ⟨base, hbase', heq⟩ := (show proj target ∈ flatten '' small from ht)
    change patch.chart (inv (proj target)) ∈ surface
    rw [← heq, hinv base hbase']
    exact ((himage ▸ mem_image_of_mem patch.chart (hsub hbase')) :
      patch.chart base ∈ surface ∩ neighborhood).1
  obtain ⟨patchRegion, hpatchRegion, hpatchEq⟩ := hembed.isInducing.isOpen_iff.mp
    (hsmall.preimage (continuous_subtype_val (p := (· ∈ domain))))
  have hcenterPatch : center ∈ patchRegion := by
    change (⟨patch.base, hbase⟩ : domain) ∈ (fun base : domain => patch.chart base) ⁻¹' patchRegion
    rw [hpatchEq]
    exact hbaseSmall
  have hcenterNeighborhood : center ∈ neighborhood :=
    ((himage ▸ mem_image_of_mem patch.chart hbase) : center ∈ surface ∩ neighborhood).2
  have hfix : ∀ target ∈ surface, target ∈ patchRegion ∩ neighborhood → retract target = target := by
    intro target ht hnear
    obtain ⟨base, hbase', rfl⟩ := himage.symm ▸ (show target ∈ surface ∩ neighborhood from ⟨ht, hnear.2⟩)
    have hbaseSmall' : base ∈ small := by
      change (⟨base, hbase'⟩ : domain) ∈ (fun pt : domain => (pt : Space dim)) ⁻¹' small
      rw [← hpatchEq]
      exact hnear.1
    exact congrArg patch.chart (hinv base hbaseSmall')
  obtain ⟨radius, hradius, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hwindow.inter (hpatchRegion.inter hopen)).mem_nhds ⟨hcenter, hcenterPatch, hcenterNeighborhood⟩)
  let bump : ContDiffBump center := ⟨radius / 2, radius, half_pos hradius, half_lt_self hradius⟩
  have hsupp : tsupport bump ⊆ window ∩ (patchRegion ∩ neighborhood) := by
    rw [bump.tsupport_eq]
    exact hball
  let collapse : Space ambient → Space ambient := fun target =>
    target + bump target • (retract target - target)
  refine ⟨collapse, ball center (radius / 2), ?_, isOpen_ball, mem_ball_self (half_pos hradius), ?_, ?_⟩
  · apply contDiff_id.add
    rw [contDiff_iff_contDiffAt]
    intro target
    by_cases ht : target ∈ tsupport bump
    · have hmem := (hsupp ht).1
      exact bump.contDiff.contDiffAt.smul
        ((hRetract.contDiffAt (hwindow.mem_nhds hmem)).sub contDiffAt_id)
    · apply (contDiffAt_const (c := (0 : Space ambient))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with near hnear
      simp only [hnear, Pi.zero_apply, zero_smul]
  · intro target ht
    have hone := bump.one_of_mem_closedBall (ball_subset_closedBall ht)
    have hmem : target ∈ closedBall center radius :=
      closedBall_subset_closedBall (half_lt_self hradius).le (ball_subset_closedBall ht)
    simpa only [collapse, hone, one_smul, add_sub_cancel] using hmap (hball hmem).1
  · intro target ht
    by_cases hsupport : target ∈ tsupport bump
    · simp only [collapse, hfix target ht (hsupp hsupport).2, sub_self, smul_zero, add_zero]
    · have hzero : bump target = 0 := by
        by_contra hn
        exact hsupport (subset_closure (show target ∈ support bump from hn))
      simp only [collapse, hzero, zero_smul, add_zero]

private theorem collapse_finite {ambient : ℕ} {surface : Set (Space ambient)} {ι : Type*}
    (collapse : ι → Space ambient → Space ambient) (region : ι → Set (Space ambient))
    (hsmooth : ∀ index, ContDiff ℝ ∞ (collapse index))
    (hfix : ∀ index target, target ∈ surface → collapse index target = target)
    (hregion : ∀ index, IsOpen (region index))
    (hmap : ∀ index, MapsTo (collapse index) (region index) surface)
    (indices : List ι) :
    ∃ foot : Space ambient → Space ambient, ContDiff ℝ ∞ foot ∧
      (∀ point ∈ surface, foot point = point) ∧
      ∀ point ∈ surface, (∃ index ∈ indices, point ∈ region index) →
        ∀ᶠ target in 𝓝 point, foot target ∈ surface := by
  induction indices with
  | nil =>
    refine ⟨id, contDiff_id, fun _ _ => rfl, ?_⟩
    rintro point hp ⟨index, hi, _⟩
    simp at hi
  | cons first rest inductionHypothesis =>
    obtain ⟨foot, hfoot, hfixed, hlocal⟩ := inductionHypothesis
    refine ⟨collapse first ∘ foot, (hsmooth first).comp hfoot, ?_, ?_⟩
    · intro point hp
      simp only [comp_apply, hfixed point hp, hfix first point hp]
    · rintro point hp ⟨index, hi, hm⟩
      rcases List.mem_cons.mp hi with heq | hr
      · subst index
        have ht : Tendsto foot (𝓝 point) (𝓝 point) := by
          have hcont : Tendsto foot (𝓝 point) (𝓝 (foot point)) := hfoot.continuous.continuousAt
          rwa [hfixed point hp] at hcont
        filter_upwards [ht ((hregion first).mem_nhds hm)] with target htarg
        exact hmap first htarg
      · filter_upwards [hlocal point hp ⟨index, hr, hm⟩] with target htarg
        rwa [comp_apply, hfix first _ htarg]

theorem round_closed_surface_cutoff_retraction : Cartan.Spec.round_closed_surface_cutoff_retraction := by
  classical
  intro dim surface closed
  let carrier := Round.inSpace surface
  have hcompact : IsCompact carrier := closed.2.1.image continuous_subtype_val
  have hcollapse (point : carrier) :
      ∃ (collapse : Space (dim + 6) → Space (dim + 6)) (region : Set (Space (dim + 6))),
        ContDiff ℝ ∞ collapse ∧ IsOpen region ∧ (point : Space (dim + 6)) ∈ region ∧
        MapsTo collapse region carrier ∧ ∀ target ∈ carrier, collapse target = target := by
    obtain ⟨patch, hpatch⟩ := closed.2.2 point point.property
    exact patch_collapse hpatch
  choose collapse region hsmooth hopen hmem hmap hfix using hcollapse
  have hcover : carrier ⊆ ⋃ point, region point := fun point hp => mem_iUnion.mpr ⟨⟨point, hp⟩, hmem _⟩
  obtain ⟨indices, hcovered⟩ := hcompact.elim_finite_subcover region hopen hcover
  obtain ⟨foot, hfoot, hfixed, hlocal⟩ :=
    collapse_finite collapse region hsmooth hfix hopen hmap indices.toList
  let domain := _root_.interior (foot ⁻¹' carrier)
  have hcontained : carrier ⊆ domain := by
    intro point hp
    obtain ⟨index, hi, hm⟩ := mem_iUnion₂.mp (hcovered hp)
    exact mem_interior_iff_mem_nhds.mpr (hlocal point hp ⟨index, Finset.mem_toList.mpr hi, hm⟩)
  obtain ⟨compactRegion, hregion, hbetween, hinside⟩ :=
    exists_compact_between hcompact isOpen_interior hcontained
  obtain ⟨cutoff, hcutoff, _, hsupport, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hcompact.isClosed hbetween
  have hsub : tsupport cutoff ⊆ compactRegion :=
    closure_minimal (hsupport ▸ interior_subset) hregion.isClosed
  exact ⟨⟨foot, cutoff, domain, isOpen_interior, hfoot, hcutoff,
    hregion.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hinside,
    fun _ ht => interior_subset (s := foot ⁻¹' carrier) ht,
    fun point hp => ⟨hfixed point hp, (hone point).mp hp⟩⟩⟩

end Cartan.Proof
