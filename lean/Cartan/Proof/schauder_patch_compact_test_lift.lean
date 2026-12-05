import Cartan.Spec.schauder_patch_compact_test_lift
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set Function

namespace Cartan.Proof

open PhysicalSchauderAtlas

theorem schauder_patch_compact_test_lift : Cartan.Spec.schauder_patch_compact_test_lift := by
  intro dim amb carrier patch test testRegular compactTest supportIn
  obtain ⟨region, regionOpen, chartImage⟩ := patch.image
  have balls : ball dim 2 ⊆ ball dim 3 := Metric.ball_subset_ball (by norm_num)
  have supportInChart := supportIn.trans balls
  have compactImage : IsCompact (patch.chart '' tsupport test) :=
    (show IsCompact (tsupport test) from compactTest).image_of_continuousOn
      (patch.regular.continuousOn.mono supportInChart)
  have imageIn : patch.chart '' tsupport test ⊆ region := by
    intro point member
    have inChart : point ∈ patch.chart '' ball dim 3 := image_mono supportInChart member
    rw [chartImage] at inChart
    exact inChart.2
  obtain ⟨weight, weightRegular, _, weightSupport, weightOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) regionOpen compactImage.isClosed imageIn
  refine ⟨fun point => weight point * test (patch.project (point - patch.origin)),
    weightRegular.mul (testRegular.comp (patch.project.contDiff.comp
      (contDiff_id.sub contDiff_const))), ?_, ?_⟩
  · intro point inner
    change weight (patch.chart point) * test (patch.project (patch.chart point - patch.origin)) = _
    rw [patch.leftInverse point (balls inner)]
    by_cases zero : test point = 0
    · rw [zero, mul_zero]
    · rw [(weightOne _).mp ⟨point, subset_tsupport test zero, rfl⟩, one_mul]
  · intro point member outside
    change weight point * test (patch.project (point - patch.origin)) = 0
    by_cases inRegion : point ∈ region
    · obtain ⟨coord, coordIn, rfl⟩ : point ∈ patch.chart '' ball dim 3 := by
        rw [chartImage]
        exact ⟨member, inRegion⟩
      rw [patch.leftInverse coord coordIn]
      apply mul_eq_zero_of_right
      by_contra nonzero
      exact outside ⟨coord, supportIn (subset_tsupport test nonzero), rfl⟩
    · have absent : point ∉ support weight := by rwa [weightSupport]
      rw [notMem_support.mp absent, zero_mul]

end Cartan.Proof
