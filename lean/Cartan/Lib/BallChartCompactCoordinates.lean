import Cartan.Lib.PhysicalSlopeCharts

noncomputable section

namespace Cartan.BallChartCompactCoordinates

open Set Metric Function Filter PhysicalSlopeCharts
open scoped Manifold Topology

theorem exists_weights_coordinates {dim amb count : ℕ} {carrier : Set (Vec amb)}
    (charts : Fin count → BallChart dim amb carrier) (compact : IsCompact carrier)
    (cover : ∀ point ∈ carrier, ∃ index, point ∈ (charts index).param '' ball 0 1) :
    ∃ (weight : Fin count → Vec amb → ℝ) (coord : Fin count → Vec amb → Vec dim),
      (∀ index, ContDiff ℝ 2 (weight index) ∧ HasCompactSupport (weight index)) ∧
      (∀ index, ContDiff ℝ 2 (coord index) ∧ HasCompactSupport (coord index) ∧
        ∀ point, coord index point ∈ ball 0 1) ∧
      (∀ point ∈ carrier, ∑ index, weight index point = 1) ∧
      ∀ index point, point ∈ carrier → weight index point ≠ 0 →
        (charts index).param (coord index point) = point := by
  classical
  let patch := fun index => (charts index).region ∩ (charts index).coord ⁻¹' ball 0 1
  have patchOpen (index) : IsOpen (patch index) :=
    (charts index).coordRegular.continuousOn.isOpen_inter_preimage (charts index).regionOpen isOpen_ball
  have covered : carrier ⊆ ⋃ index, patch index := by
    intro point member
    obtain ⟨index, base, unitMem, rfl⟩ := cover point member
    have largeMem : base ∈ ball (0 : Vec dim) 4 := ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4) unitMem
    have inRegion := (charts index).image_eq ▸ mem_image_of_mem (charts index).param largeMem
    refine mem_iUnion.mpr ⟨index, inRegion.2, ?_⟩
    change (charts index).coord ((charts index).param base) ∈ ball 0 1
    rwa [(charts index).leftInverse largeMem]
  obtain ⟨small, smallCover, smallOpen, inside, compactClosure⟩ :=
    exists_subset_iUnion_closure_subset_t2space compact patchOpen (fun _ _ => Set.toFinite _) covered
  obtain ⟨partition, subordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Vec amb)) compact.isClosed small smallOpen smallCover
  let weight : Fin count → Vec amb → ℝ := fun index => partition index
  have build (index : Fin count) : ∃ coord : Vec amb → Vec dim,
      (ContDiff ℝ 2 coord ∧ HasCompactSupport coord ∧ ∀ point, coord point ∈ ball 0 1) ∧
      ∀ point ∈ carrier, weight index point ≠ 0 → (charts index).param (coord point) = point := by
    obtain ⟨cut, cutSmooth, cutRange, cutSupp, cutOne⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := 2) (smallOpen index)
        (isClosed_tsupport (weight index)) (subordinate index)
    have supportEq : tsupport cut = closure (small index) := congrArg closure cutSupp
    let coord := fun point => cut point • (charts index).coord point
    have suppSub : tsupport coord ⊆ closure (small index) :=
      (tsupport_smul_subset_left cut (charts index).coord).trans supportEq.subset
    refine ⟨coord, ⟨?_, (compactClosure index).of_isClosed_subset (isClosed_tsupport _) suppSub, ?_⟩, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro point
      by_cases mem : point ∈ tsupport cut
      · have reg := (inside index (supportEq ▸ mem)).1
        exact cutSmooth.contDiffAt.smul ((charts index).coordRegular.contDiffAt
          ((charts index).regionOpen.mem_nhds reg))
      · have zeroNear : coord =ᶠ[𝓝 point] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp mem] with base zeroValue
          simp [coord, show cut base = 0 from zeroValue]
        exact contDiffAt_const.congr_of_eventuallyEq zeroNear
    · intro point
      by_cases mem : point ∈ support cut
      · have unitMem : (charts index).coord point ∈ ball 0 1 :=
          (inside index (subset_closure (cutSupp ▸ mem))).2
        have cap := cutRange (mem_range_self point)
        rw [mem_ball_zero_iff] at unitMem ⊢
        rw [show coord point = cut point • (charts index).coord point from rfl,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg cap.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) cap.2).trans_lt unitMem
      · simp [coord, notMem_support.mp mem]
    · intro point member nonzero
      have supp : point ∈ tsupport (weight index) := subset_tsupport _ nonzero
      have reg := (inside index (subset_closure (subordinate index supp))).1
      have imageMem : point ∈ (charts index).param '' ball 0 4 :=
        (charts index).image_eq.symm ▸ (show point ∈ carrier ∩ (charts index).region from ⟨member, reg⟩)
      obtain ⟨base, largeMem, rfl⟩ := imageMem
      simp only [coord, (cutOne _).mp supp, one_smul, (charts index).leftInverse largeMem]
  choose coord coordProps agrees using build
  refine ⟨weight, coord, ?_, coordProps, ?_, agrees⟩
  · intro index
    exact ⟨(contMDiff_iff_contDiff.mp (partition index).contMDiff).of_le (by decide),
      (compactClosure index).of_isClosed_subset (isClosed_tsupport _) ((subordinate index).trans subset_closure)⟩
  · intro point member
    simpa only [weight, finsum_eq_sum_of_fintype] using partition.sum_eq_one member

end Cartan.BallChartCompactCoordinates
