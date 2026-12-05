import Cartan.Lib.FoldedGateSheetLimits

noncomputable section

open Set Filter Metric Topology Function
open scoped ContDiff

namespace Cartan.SheetWindowRetraction

open FoldedGateImages FoldedGateSheetLimits

abbrev carrier {dim : ℕ} (surface : Surface dim) : Set (Vec (dim + 6)) :=
  Round.inSpace (surface : Set _)

theorem compact_carrier {dim : ℕ} (surface : Surface dim) : IsCompact (carrier surface) :=
  surface.isCompact.image continuous_subtype_val

theorem chart_read {dim : ℕ} {surface : Surface dim} {window : Window dim} {chart : SheetMap dim}
    (present : window.Presents surface chart) {point : Vec (dim + 6)}
    (member : point ∈ carrier surface) (inside : point ∈ window.region) :
    window.coordinate point ∈ closedBall 0 1 ∧ chart (window.coordinate point) = point := by
  obtain ⟨base, bound, rfl⟩ := present.2.2 ⟨member, inside⟩
  rw [(present.2.1 base (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) bound)).2]
  exact ⟨bound, rfl⟩

theorem eventually_subset {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (convergence : Tendsto surfaces atTop (𝓝 limit)) {region : Set (Vec (dim + 6))}
    (opened : IsOpen region) (contains : carrier limit ⊆ region) :
    ∀ᶠ index in atTop, carrier (surfaces index) ⊆ region := by
  let patch : Set (Sphere (dim + 5)) := Subtype.val ⁻¹' region
  have includes : (limit : Set _) ⊆ patch := fun point member => contains ⟨point, member, rfl⟩
  have near := (TopologicalSpace.Compacts.isOpen_subsets_of_isOpen
    (opened.preimage (continuous_subtype_val (p := (· ∈ sphere (0 : Vec (dim + 6)) 1))))).mem_nhds
      (x := limit) includes
  filter_upwards [convergence.eventually near] with index fits
  rintro _ ⟨point, member, rfl⟩
  exact fits member

private theorem window_collapse {dim : ℕ} {surface : Surface dim} {window : Window dim}
    {chart : SheetMap dim} (present : window.Presents surface chart) {point : Vec (dim + 6)}
    (member : point ∈ carrier surface) (inside : point ∈ window.region) :
    ∃ collapse : Vec (dim + 6) → Vec (dim + 6), ContDiff ℝ ∞ collapse ∧
      EqOn collapse id (carrier surface) ∧ ∀ᶠ arg in 𝓝 point, collapse arg ∈ carrier surface := by
  let region := window.region ∩ window.coordinate ⁻¹' ball 0 2
  have opened : IsOpen region := window.region_open.inter (isOpen_ball.preimage window.coordinate_smooth.continuous)
  have regionMem : point ∈ region := ⟨inside, closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)
    (chart_read present member inside).1⟩
  obtain ⟨radius, positive, fits⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds regionMem)
  let bump : ContDiffBump point := ⟨radius / 2, radius, half_pos positive, half_lt_self positive⟩
  have support : tsupport bump ⊆ region := bump.tsupport_eq ▸ fits
  let collapse := fun arg => arg + bump arg • (chart (window.coordinate arg) - arg)
  refine ⟨collapse, contDiff_id.add ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro arg
    by_cases hit : arg ∈ tsupport bump
    · have inner := (support hit).2
      exact bump.contDiff.contDiffAt.smul ((((present.1 _ inner).contDiffAt
        (isOpen_ball.mem_nhds inner)).comp arg window.coordinate_smooth.contDiffAt).sub contDiffAt_id)
    · apply (contDiffAt_const (c := (0 : Vec (dim + 6)))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hit] with other vanishes
      simp [vanishes]
  · intro arg onSheet
    by_cases hit : bump arg = 0
    · simp [collapse, hit]
    · simp [collapse, (chart_read present onSheet (support (subset_closure hit)).1).2]
  · filter_upwards [ball_mem_nhds point (half_pos positive)] with arg close
    have inner := (fits (ball_subset_closedBall (ball_subset_ball (half_le_self positive.le) close))).2
    simpa [collapse, bump.one_of_mem_closedBall (ball_subset_closedBall close)] using
      (present.2.1 (window.coordinate arg) inner).1

theorem smooth_retraction {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (sheets : SmoothSheetLimit surfaces limit) :
    ∃ (retract : Vec (dim + 6) → Vec (dim + 6)) (region : Set (Vec (dim + 6))),
      ContDiff ℝ ∞ retract ∧ EqOn retract id (carrier limit) ∧ IsOpen region ∧
      carrier limit ⊆ region ∧ MapsTo retract region (carrier limit) := by
  let holds := fun part : Set (Vec (dim + 6)) => ∃ retract : Vec (dim + 6) → Vec (dim + 6),
    ContDiff ℝ ∞ retract ∧ EqOn retract id (carrier limit) ∧
      ∀ point ∈ part, point ∈ carrier limit → ∀ᶠ arg in 𝓝 point, retract arg ∈ carrier limit
  have whole : holds (carrier limit) := by
    apply (compact_carrier limit).induction_on (p := holds)
    · exact ⟨id, contDiff_id, fun _ _ => rfl, by simp⟩
    · rintro small large sub ⟨retract, reg, fixed, enters⟩
      exact ⟨retract, reg, fixed, fun point hp => enters point (sub hp)⟩
    · rintro left right ⟨first, regFirst, fixFirst, entersFirst⟩ ⟨second, regSecond, fixSecond, entersSecond⟩
      refine ⟨second ∘ first, regSecond.comp regFirst, fun point hp => ?_, ?_⟩
      · change second (first point) = point
        rw [fixFirst hp, id_eq, fixSecond hp, id_eq]
      · intro point hp onSheet
        rcases hp with hp | hp
        · filter_upwards [entersFirst point hp onSheet] with arg member
          change second (first arg) ∈ carrier limit
          rwa [fixSecond member]
        · have near := regFirst.continuous.tendsto point
          rw [fixFirst onSheet, id_eq] at near
          exact near.eventually (entersSecond point hp onSheet)
    · rintro _ ⟨point, member, rfl⟩
      obtain ⟨window, _, chart, inside, present, _⟩ := sheets.2 point member
      obtain ⟨collapse, reg, fixed, near⟩ := window_collapse present ⟨point, member, rfl⟩ inside
      let region := _root_.interior (collapse ⁻¹' carrier limit)
      have hit : point.val ∈ region := mem_interior_iff_mem_nhds.mpr near
      exact ⟨region, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hit), collapse, reg, fixed,
        fun arg ha _ => mem_interior_iff_mem_nhds.mp ha⟩
  obtain ⟨retract, reg, fixed, enters⟩ := whole
  exact ⟨retract, _root_.interior (retract ⁻¹' carrier limit), reg, fixed, isOpen_interior,
    fun point hp => mem_interior_iff_mem_nhds.mpr (enters point hp hp),
    fun _ hp => interior_subset (s := retract ⁻¹' carrier limit) hp⟩

end Cartan.SheetWindowRetraction
