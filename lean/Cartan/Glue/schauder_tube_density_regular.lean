import Cartan.Spec.schauder_tube_density_regular
import Cartan.Spec.schauder_center_patch_source_lift
import Cartan.Spec.schauder_patch_ray_from_smooth_source_lift
import Cartan.Spec.schauder_patch_ray_rank_from_source_tube
import Cartan.Spec.schauder_slope_gram_positive_of_ray_rank
import Cartan.Spec.schauder_density_regular_of_smooth_ray_positive_gram

namespace Cartan.Glue

theorem schauder_tube_density_regular :
    Cartan.Spec.schauder_center_patch_source_lift →
    Cartan.Spec.schauder_patch_ray_from_smooth_source_lift →
    Cartan.Spec.schauder_patch_ray_rank_from_source_tube →
    Cartan.Spec.schauder_slope_gram_positive_of_ray_rank →
    Cartan.Spec.schauder_density_regular_of_smooth_ray_positive_gram →
    Cartan.Spec.schauder_tube_density_regular := by
  intro sourceLift smoothRay rayRank positiveGram regularDensity
  intro k center normal tube patch
  obtain ⟨parametrize, hembed, hrange, _, hnormal, _, htubeRank⟩ := tube.parametrization
  obtain ⟨lift, hlift, hchart⟩ := sourceLift k _ parametrize hembed hrange patch
  have hsmooth := smoothRay k _ patch.chart normal parametrize lift
    (patch.regular.of_le (by decide)) hnormal hlift hchart
  have hrank := rayRank k _ patch normal parametrize lift hembed hnormal hlift hchart
    (fun point hheight => htubeRank point ⟨Set.mem_univ _, hheight⟩)
  have hsubset : PhysicalSchauderAtlas.ball (k + 4) 2 ⊆
      PhysicalSchauderAtlas.ball (k + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have hsmoothSmall := hsmooth.mono (t := PatchRayGram.rayDomain
    (PhysicalSchauderAtlas.ball (k + 4) 2)) (fun _ hp => ⟨hsubset hp.1, hp.2⟩)
  have hopen : IsOpen (PatchRayGram.rayDomain (PhysicalSchauderAtlas.ball (k + 4) 2)) :=
    (Metric.isOpen_ball.preimage continuous_fst).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  apply regularDensity _ _ _ _ _ Metric.isOpen_ball hsmoothSmall
  exact positiveGram _ _ _ _ _ Metric.isOpen_ball
    (fun point hp => (hsmoothSmall.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by decide))
    (fun point hp => hrank point ⟨hsubset hp.1, hp.2⟩)

end Cartan.Glue
