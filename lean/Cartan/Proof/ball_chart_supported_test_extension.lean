import Cartan.Spec.ball_chart_supported_test_extension
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace Cartan.Proof

open Set Metric Function Filter
open scoped Topology

theorem ball_chart_supported_test_extension : Cartan.Spec.ball_chart_supported_test_extension := by
  intro dim amb carrier chart test testRegular compact supported
  have inBall : tsupport test ⊆ ball (0 : Vec dim) 4 :=
    supported.trans (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4))
  have compactImage : IsCompact (chart.param '' tsupport test) :=
    compact.isCompact.image_of_continuousOn (chart.paramRegular.continuousOn.mono inBall)
  have inRegion : chart.param '' tsupport test ⊆ chart.region :=
    (image_mono inBall).trans (chart.image_eq.subset.trans inter_subset_right)
  obtain ⟨box, boxCompact, insideBox, boxInRegion⟩ :=
    exists_compact_between compactImage chart.regionOpen inRegion
  obtain ⟨cut, cutRegular, _, cutSupport, cutOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) isOpen_interior compactImage.isClosed insideBox
  have supportInRegion : tsupport cut ⊆ chart.region := by
    apply Subset.trans _ boxInRegion
    exact closure_minimal (cutSupport ▸ interior_subset) boxCompact.isClosed
  let lift := fun point => cut point * test (chart.coord point)
  refine ⟨lift, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro point
    by_cases member : point ∈ tsupport cut
    · exact cutRegular.contDiffAt.mul (testRegular.contDiffAt.comp point
        (chart.coordRegular.contDiffAt (chart.regionOpen.mem_nhds (supportInRegion member))))
    · have zeroNear : lift =ᶠ[𝓝 point] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with near zero
        simp [lift, show cut near = 0 from zero]
      exact contDiffAt_const.congr_of_eventuallyEq zeroNear
  · intro base member
    change cut (chart.param base) * test (chart.coord (chart.param base)) = test base
    rw [chart.leftInverse member]
    by_cases zero : test base = 0
    · simp [zero]
    · rw [(cutOne _).mp (mem_image_of_mem _ (subset_tsupport test zero)), one_mul]
  · intro point outside
    have zero : cut point = 0 := notMem_support.mp (fun mem =>
      outside.2 (supportInRegion (subset_tsupport cut mem)))
    simp [lift, zero]

end Cartan.Proof
