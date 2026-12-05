import Cartan.Spec.round_normal_area_eq_integrated_jacobian_near_zero
import Cartan.Lib.RoundNormalAreaTransport
import Cartan.Lib.RoundNormalAreaImage

noncomputable section

open Set MeasureTheory Filter Topology Cartan.Round Cartan.NormalTube Cartan.RoundAreaTransport
open scoped ContDiff ENNReal

namespace Cartan.Proof

theorem round_normal_area_eq_integrated_jacobian_near_zero :
    Cartan.Spec.round_normal_area_eq_integrated_jacobian_near_zero := by
  intro formula k surface hs normal speed hn hu
  obtain ⟨radius, tube⟩ := exists_tubeData hs hn
  filter_upwards [eventually_small_height hs hn hu tube.pos] with time hsmall
  let height := fun point => time * speed point
  let deform := displace normal height
  have hh : SmoothAlong (k + 4) (inSpace surface) height :=
    fun point patch hp => contDiffAt_const.mul (hu point patch hp)
  have harea := area_image_eq_integral formula tube.compact hs.2.2 tube.sphere hn
    (smoothAlong_displace hn hh) (displace_closedEmbedding tube hs hn hh hsmall)
    (fun hc _ hb => displace_chart_injective tube hh hsmall hc hb)
  let incl : Cartan.Sphere (k + 5) → Space (k + 6) := Subtype.val
  have hiso : Isometry incl := isometry_subtype_coe
  have he : MeasurableEmbedding incl := MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have hdim : 0 ≤ (k : ℝ) + 4 := by positivity
  have hsource : incl ⁻¹' inSpace surface = surface := Subtype.coe_injective.preimage_image surface
  have hsub : inSpace surface ⊆ range incl := image_subset_range _ _
  have hmeasure : ((μH[(k : ℝ) + 4] : Measure (Cartan.Sphere (k + 5))).map incl).restrict (inSpace surface) =
      (μH[(k : ℝ) + 4] : Measure (Space (k + 6))).restrict (inSpace surface) := by
    rw [hiso.map_hausdorffMeasure (Or.inl hdim), Measure.restrict_restrict tube.compact.isClosed.measurableSet,
      inter_eq_self_of_subset_left hsub]
  have hint := he.setIntegral_map (μ := μH[(k : ℝ) + 4]) (areaRatio (k + 4) (inSpace surface) deform)
    (inSpace surface)
  rw [hsource, hmeasure] at hint
  change (μH[(k : ℝ) + 4] (graph surface normal height)).toReal = _
  rw [← hiso.hausdorffMeasure_image (Or.inl hdim) (graph surface normal height)]
  change (μH[(k : ℝ) + 4] (inSpace (graph surface normal height))).toReal = _
  rw [displace_image tube, harea]
  exact hint

end Cartan.Proof
