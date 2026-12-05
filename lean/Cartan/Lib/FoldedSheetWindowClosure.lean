import Cartan.Lib.FoldedGateSheetLimits

open Set Filter Metric Topology TopologicalSpace
open scoped ContDiff

namespace Cartan.FoldedSheetWindowClosure

open FoldedGateImages FoldedGateSheetLimits

private theorem mem_limit {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (surfaceConv : Tendsto surfaces atTop (𝓝 limit)) {points : ℕ → Vec (dim + 6)}
    {point : Vec (dim + 6)} (pointConv : Tendsto points atTop (𝓝 point))
    (members : ∀ᶠ index in atTop, points index ∈ Round.inSpace (surfaces index : Set _)) :
    point ∈ Round.inSpace (limit : Set _) := by
  by_contra outside
  have compact : IsCompact (Round.inSpace (dim := dim + 4) (limit : Set (Sphere (dim + 5)))) :=
    limit.isCompact.image continuous_subtype_val
  obtain ⟨around, away, hopen, aopen, cover, near, disj⟩ :=
    SeparatedNhds.of_isCompact_isCompact compact (isCompact_singleton (x := point))
      (Set.disjoint_singleton_right.mpr outside)
  let region : Set (Sphere (dim + 5)) := Subtype.val ⁻¹' around
  have upper : ∀ᶠ index in atTop, (surfaces index : Set _) ⊆ region :=
    surfaceConv.eventually ((Compacts.isOpen_subsets_of_isOpen (hopen.preimage continuous_subtype_val)).mem_nhds
      (show (limit : Set _) ⊆ region from fun val hv => cover ⟨val, hv, rfl⟩))
  have both := upper.and (members.and (pointConv.eventually (aopen.mem_nhds (near (mem_singleton point)))))
  obtain ⟨index, hupper, ⟨val, hv, hval⟩, haway⟩ := both.exists
  exact Set.disjoint_left.mp disj (hval ▸ hupper hv) haway

theorem presents {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (surfaceConv : Tendsto surfaces atTop (𝓝 limit)) {window : Window dim}
    {charts : ℕ → SheetMap dim} {chart : SheetMap dim}
    (present : ∀ᶠ index in atTop, window.Presents (surfaces index) (charts index))
    (smooth : ContDiffOn ℝ ∞ chart (ball 0 2))
    (conv : TendstoLocallyUniformlyOn charts chart atTop (ball 0 2)) :
    window.Presents limit chart := by
  refine ⟨smooth, ?_, ?_⟩
  · intro base inside
    have pt := conv.tendsto_at inside
    refine ⟨mem_limit surfaceConv pt (present.mono fun index pres => (pres.2.1 base inside).1), ?_⟩
    exact tendsto_nhds_unique (window.coordinate_smooth.continuous.continuousAt.tendsto.comp pt)
      (tendsto_const_nhds.congr' (present.mono fun index pres => (pres.2.1 base inside).2.symm))
  · rintro _ ⟨⟨point, member, rfl⟩, inside⟩
    have lower : LowerHemicontinuousAt (fun surface : Surface dim => (surface : Set (Sphere (dim + 5)))) limit :=
      lowerHemicontinuousAt_iff.mpr fun region opened hit =>
        (Compacts.isOpen_inter_nonempty_of_isOpen opened).mem_nhds hit
    obtain ⟨points, members, toward⟩ := lower.exists_seq_tendsto surfaceConv member
    let bases := fun index => window.coordinate (points index).val
    let base := window.coordinate point.val
    have pointConv : Tendsto (fun index => (points index).val) atTop (𝓝 point.val) :=
      continuous_subtype_val.continuousAt.tendsto.comp toward
    have baseConv : Tendsto bases atTop (𝓝 base) := window.coordinate_smooth.continuous.continuousAt.tendsto.comp pointConv
    have oneTwo : closedBall (0 : Vec (dim + 4)) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
    have lifts : ∀ᶠ index in atTop, bases index ∈ closedBall 0 1 ∧ charts index (bases index) = (points index).val := by
      filter_upwards [members, present, pointConv.eventually (window.region_open.mem_nhds inside)] with index belongs pres inWindow
      obtain ⟨pre, inOne, imageEq⟩ := pres.2.2 ⟨⟨points index, belongs, rfl⟩, inWindow⟩
      have readback : bases index = pre := by
        change window.coordinate (points index).val = pre
        rw [← imageEq]
        exact (pres.2.1 pre (oneTwo inOne)).2
      exact readback.symm ▸ ⟨inOne, imageEq⟩
    have inOne := isClosed_closedBall.mem_of_tendsto baseConv (lifts.mono fun _ lift => lift.1)
    have inTwo := oneTwo inOne
    have evalConv := conv.tendsto_comp (smooth.continuousOn base inTwo) inTwo
      (show Tendsto bases atTop (𝓝[ball 0 2] base) by rwa [isOpen_ball.nhdsWithin_eq inTwo])
    exact ⟨base, inOne, tendsto_nhds_unique evalConv (pointConv.congr' (lifts.mono fun _ lift => lift.2.symm))⟩

end Cartan.FoldedSheetWindowClosure
