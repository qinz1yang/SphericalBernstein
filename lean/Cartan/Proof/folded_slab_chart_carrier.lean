import Cartan.Spec.folded_slab_chart_carrier
import Cartan.Lib.FoldedSlabChartRayLaws
import Cartan.Lib.FoldedBracketingRadial

noncomputable section

namespace Cartan.Proof

open Set Metric AngularCylinder FoldedCoreSlab FoldedSlabRayCoordinates FoldedSlabChartRayLaws
open scoped ContDiff

theorem folded_slab_chart_carrier : Cartan.Spec.folded_slab_chart_carrier := by
  intro param positive sectionMap height chart angular field lifted bound
  have readBase : MapsTo (fun point => (chart.read point).1) (chart.forward '' domain) base := by
    rintro _ ⟨source, member, rfl⟩
    change (chart.read (chart.forward source)).1 ∈ base
    rw [chart.left_inverse member]
    exact member.1
  let graph : LevelGraph 6 := {
    tube := chart.forward '' domain
    tube_open := chart.open_image
    distance := chart.distance
    defining := fun point => (chart.read point).2 - field (chart.read point).1
    smooth_distance := chart.smooth_read.snd
    smooth_defining := chart.smooth_read.snd.sub (lifted.1.comp chart.smooth_read.fst readBase)
    angular_unit := angular }
  let sites : Set Base := Icc (Real.log (1 / 3)) (Real.log 12) ×ˢ sphere (0 : Vec 5) 1
  let draw (site : Base) := chart.forward (site, field site)
  have log_mem (logq : ℝ) : logq ∈ Icc (Real.log (1 / 3)) (Real.log 12) ↔
      Real.exp logq ∈ Icc (1 / 3) 12 :=
    and_congr (Real.log_le_iff_le_exp (by norm_num)) (Real.le_log_iff_exp_le (by norm_num))
  have time_mem (logq : ℝ) : timeAt param logq ∈ timeStrip param (1 / 3) 12 ↔
      Real.exp logq ∈ Icc (1 / 3) 12 := by
    change radialVariable param (FoldedBracketingRadial.toTime param logq) ∈ Icc (1 / 3) 12 ↔ _
    rw [FoldedBracketingRadial.radius_time positive]
  have widen {radius : ℝ} (member : radius ∈ Icc (1 / 3) 12) : radius ∈ Ioo (1 / 4) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) member.1, lt_of_le_of_lt member.2 (by norm_num)⟩
  have graph_mem : ∀ site ∈ sites, (site, field site) ∈ domain := by
    rintro ⟨logq, matrix⟩ member
    have radial := widen ((log_mem logq).mp member.1)
    obtain ⟨label, valid, rotation, rfl⟩ := direction_presentation (mem_sphere_zero_iff_norm.mp member.2)
    rw [lifted.2 logq radial label valid rotation]
    exact unit_source_mem radial label rotation ((bound logq label valid).trans_lt (by norm_num))
  have image_eq : bufferCarrier param graph = draw '' sites := by
    ext point
    constructor
    · rintro ⟨⟨⟨source, member, rfl⟩, unit, zero⟩, time⟩
      obtain ⟨clock, length⟩ := forward_coordinates chart source member
      rw [clock] at time
      change (chart.read (chart.forward source)).2 - field (chart.read (chart.forward source)).1 = 0 at zero
      rw [chart.left_inverse member, sub_eq_zero] at zero
      refine ⟨source.1, ⟨(log_mem _).mpr ((time_mem _).mp time),
        mem_sphere_zero_iff_norm.mpr (length.symm.trans unit)⟩, ?_⟩
      change chart.forward (source.1, field source.1) = chart.forward source
      rw [← zero]
    · rintro ⟨site, member, rfl⟩
      have inside := graph_mem site member
      obtain ⟨clock, length⟩ := forward_coordinates chart (site, field site) inside
      refine ⟨⟨⟨(site, field site), inside, rfl⟩,
        length.trans (mem_sphere_zero_iff_norm.mp member.2), ?_⟩, ?_⟩
      · change (chart.read (chart.forward (site, field site))).2 -
          field (chart.read (chart.forward (site, field site))).1 = 0
        rw [chart.left_inverse inside, sub_self]
      · change (chart.forward (site, field site)).1 ∈ timeStrip param (1 / 3) 12
        rw [clock]
        exact (time_mem _).mpr ((log_mem _).mp member.1)
  refine ⟨graph, ?_, ?_, ?_⟩
  · intro logq radial label valid offset small rotation
    have inside := unit_source_mem radial label rotation small
    have value := forward_unit chart radial valid small rotation
    have inverse : chart.read (ray param sectionMap logq label offset rotation) =
        ((logq, matrixDirection label rotation), offset) := by
      rw [← value, chart.left_inverse inside]
    refine ⟨⟨_, inside, value⟩, (chart.ray_values logq radial label valid offset small rotation).1,
      congrArg Prod.snd inverse, ?_⟩
    change (chart.read (ray param sectionMap logq label offset rotation)).2 -
      field (chart.read (ray param sectionMap logq label offset rotation)).1 = _
    rw [inverse, lifted.2 logq radial label valid rotation]
  · intro point member
    rw [image_eq] at member
    obtain ⟨⟨logq, matrix⟩, site_mem, rfl⟩ := member
    have radial := (log_mem logq).mp site_mem.1
    obtain ⟨label, valid, rotation, rfl⟩ := direction_presentation (mem_sphere_zero_iff_norm.mp site_mem.2)
    refine ⟨logq, radial, label, valid, rotation, ?_⟩
    change chart.forward ((logq, matrixDirection label rotation), field (logq, matrixDirection label rotation)) = _
    rw [lifted.2 logq (widen radial) label valid rotation]
    exact forward_unit chart (widen radial) valid ((bound logq label valid).trans_lt (by norm_num)) rotation
  · rw [image_eq]
    have compact : IsCompact sites := isCompact_Icc.prod (isCompact_sphere _ _)
    apply (compact.image_of_continuousOn ?_).isClosed
    exact chart.smooth_forward.continuousOn.comp
      (continuousOn_id.prodMk (lifted.1.continuousOn.mono fun site member => (graph_mem site member).1)) graph_mem

end Cartan.Proof
