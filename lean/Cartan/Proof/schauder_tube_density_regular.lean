import Cartan.Spec.schauder_tube_density_regular
import Cartan.Lib.SchauderRayGramRegularity
import Cartan.Lib.SchauderChartRayImmersion

namespace Cartan.Proof

theorem schauder_tube_density_regular : Cartan.Spec.schauder_tube_density_regular := by
  intro dim center normal tube patch jet member
  obtain ⟨inside, short⟩ := member
  have inPatch : jet.1 ∈ PhysicalSchauderAtlas.ball (dim + 4) 3 :=
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) inside
  obtain ⟨normalSmooth, rank⟩ := SchauderChartRayImmersion.patch_data_at tube patch inPatch
  exact (SchauderRayGramRegularity.density_contDiffAt (jet := jet)
    ((patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inPatch)).of_le (by decide))
    normalSmooth (rank jet.2.1 short.le)).contDiffWithinAt

end Cartan.Proof
