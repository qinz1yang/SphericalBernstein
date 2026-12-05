import Cartan.Lib.SchauderAffineChartData
import Cartan.Lib.PhysicalSchauderAtlas

noncomputable section

open Set Metric Manifold
open scoped ContDiff Manifold BigOperators

namespace Cartan.SchauderGraphFiniteCover

open SchauderAffineChartData

theorem atlas_of_centeredGraphs {dim amb : ℕ} {carrier : Set (Vec amb)}
    (compact : IsCompact carrier)
    (charts : ∀ origin ∈ carrier, Nonempty (CenteredGraph dim amb carrier origin)) :
    Nonempty (PhysicalSchauderAtlas.Atlas dim amb carrier) := by
  classical
  let graph (origin : carrier) := (charts origin origin.property).some
  let window (origin : carrier) : Set (Vec amb) :=
    (graph origin).region ∩ (fun point => (graph origin).project (point - origin.val)) ⁻¹' ball 0 1 ∩
      ball origin.val 1
  have openWindow (origin : carrier) : IsOpen (window origin) :=
    ((graph origin).openRegion.inter (isOpen_ball.preimage
      ((graph origin).project.continuous.comp (continuous_id.sub continuous_const)))).inter isOpen_ball
  have covers : carrier ⊆ ⋃ origin, window origin := by
    intro point member
    let origin : carrier := ⟨point, member⟩
    have atZero : (graph origin).chart 0 ∈ carrier ∩ (graph origin).region := by
      rw [← (graph origin).image]
      exact mem_image_of_mem _ (mem_ball_self (by norm_num))
    rw [(graph origin).chart_zero] at atZero
    apply mem_iUnion_of_mem origin
    refine ⟨⟨atZero.2, ?_⟩, mem_ball_self (by norm_num)⟩
    simp [origin]
  obtain ⟨selected, subcover⟩ := compact.elim_finite_subcover window openWindow covers
  let count := Fintype.card selected
  let equiv := Fintype.equivFin selected
  let origin (index : Fin count) : carrier := (equiv.symm index).val
  have finiteCover : carrier ⊆ ⋃ index : Fin count, window (origin index) := by
    intro point hp
    obtain ⟨site, hsite⟩ := mem_iUnion.mp (subcover hp)
    obtain ⟨hsel, hwin⟩ := mem_iUnion.mp hsite
    apply mem_iUnion_of_mem (equiv ⟨site, hsel⟩)
    simpa [origin] using hwin
  obtain ⟨weights, subordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Vec amb))
    compact.isClosed (fun index => window (origin index)) (fun index => openWindow _) finiteCover
  let patch (index : Fin count) : PhysicalSchauderAtlas.Patch dim amb carrier := {
    chart := (graph (origin index)).chart
    origin := (origin index).val
    project := (graph (origin index)).project
    cutoff := weights index
    regular := (graph (origin index)).regular
    image := ⟨_, (graph (origin index)).openRegion, (graph (origin index)).image⟩
    leftInverse := (graph (origin index)).leftInverse
    cutoffRegular := (contMDiff_iff_contDiff.mp (weights index).contMDiff).of_le (by simp)
    cutoffCompact := (isCompact_closedBall (origin index).val 1).of_isClosed_subset isClosed_closure
      (fun _ hp => ball_subset_closedBall ((subordinate index hp).2))
    cutoffInside := fun _ hp => (subordinate index hp).1.2
    recovers := by
      intro point hp hs
      have inImage : point ∈ (graph (origin index)).chart '' ball 0 3 := by
        rw [(graph (origin index)).image]
        exact ⟨hp, (subordinate index hs).1.1⟩
      obtain ⟨coord, hc, rfl⟩ := inImage
      rw [(graph (origin index)).leftInverse coord hc] }
  refine ⟨⟨count, patch, fun point member => ?_⟩⟩
  simpa only [patch, finsum_eq_sum_of_fintype] using weights.sum_eq_one member

end Cartan.SchauderGraphFiniteCover
