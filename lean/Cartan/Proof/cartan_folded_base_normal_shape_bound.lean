import Cartan.Spec.cartan_folded_base_normal_shape_bound
import Cartan.Lib.FoldedShapeSphereClosure
import Cartan.Lib.FoldedNormalSectionEstimate

noncomputable section

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.Proof

open PhysicalTubeTransfer PhysicalChamberOrbitChords FoldedNormalSectionSamples FoldedNormalOrbitComparison
  FoldedShapeSphereClosure FoldedNormalSectionEstimate

private def reflected (site : ℝ × ℝ) : ℝ × ℝ := (site.1, -site.2)

private theorem point_reflect (center : PhysicalCenter) (site : ℝ × ℝ) :
    point center site = FoldedLabelReflection.mirror (point center (reflected site)) := by
  simpa only [point, physicalFrame, reflected, neg_neg] using
    congrArg Prod.fst (FoldedLabelReflection.frame_neg center.baseStretch center.turnStretch center.base site.1 (-site.2))

private theorem normal_reflect (center : PhysicalCenter) (site : ℝ × ℝ) :
    normalAt center site = -FoldedLabelReflection.mirror (normalAt center (reflected site)) := by
  simpa only [normalAt, physicalFrame, reflected, neg_neg] using
    congrArg Prod.snd (FoldedLabelReflection.frame_neg center.baseStretch center.turnStretch center.base site.1 (-site.2))

private def sectionEstimate (center : PhysicalCenter) (pair : ℝ × ℝ) :=
  orderedPair 48 (point center pair) (normalAt center pair) ∧
    ∀ᶠ other in 𝓝 pair, dist (normalAt center other) (normalAt center pair) ≤ 48 * dist (point center other) (point center pair)

private theorem signed_estimate (center : PhysicalCenter)
    (positive : ∀ site : ℝ × ℝ, interior site.1 site.2 → sectionEstimate center site)
    {site : ℝ × ℝ} (member : site ∈ signedRegular) : sectionEstimate center site := by
  rcases member.2 with negative | pos
  · have other : interior (reflected site).1 (reflected site).2 :=
      ⟨member.1, neg_pos.mpr negative.2, by change -site.2 < _; linarith [negative.1]⟩
    have data := positive (reflected site) other
    refine ⟨?_, ?_⟩
    · rw [point_reflect center site, normal_reflect center site]
      exact mirror_pair data.1
    · have cont : Continuous reflected := continuous_fst.prodMk continuous_snd.neg
      filter_upwards [cont.continuousAt.tendsto.eventually data.2] with arg harg
      rw [point_reflect center site, normal_reflect center site, point_reflect center arg, normal_reflect center arg,
        dist_neg_neg, mirror_dist, mirror_dist]
      exact harg
  · exact positive site ⟨member.1, pos⟩

private theorem signed_in_box {pair : ℝ × ℝ} (regular : pair ∈ signedRegular) : pair ∈ PhysicalChamberOrbitChords.box := by
  refine ⟨Ioo_subset_Icc_self regular.1, ?_⟩
  rcases regular.2 with neg | pos
  · exact ⟨neg.1.le, by linarith [neg.2, Real.pi_pos]⟩
  · exact ⟨by linarith [pos.1, Real.pi_pos], pos.2.le⟩

private theorem sample_chords (coverage : Spec.cartan_folded_base_source_coverage)
    {dim : ℕ} (positive : 0 < dim) {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}
    (ps : Samples (fun xx zz => (physicalFrame center xx zz).1) (position base))
    (ns : Samples (fun xx zz => (physicalFrame center xx zz).2) (variation base normal))
    (sections : ∀ site ∈ signedRegular, sectionEstimate center site)
    (rot : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) {site : ℝ × ℝ} (member : site ∈ signedRegular) :
    let foot := footAt rot axis unit site
    ∀ᶠ other in 𝓝 foot, dist (variation base normal other) (variation base normal foot) ≤
      48 * dist (position base other) (position base foot) := by
  let foot := footAt rot axis unit site
  have inBox := signed_in_box member
  have localData := sections site member
  have openSigned : IsOpen signedRegular := isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)
  have joint : ∀ᶠ arg in 𝓝 site, arg ∈ signedRegular ∧ dist (normalAt center arg) (normalAt center site) ≤
      48 * dist (point center arg) (point center site) := inter_mem (openSigned.mem_nhds member) localData.2
  obtain ⟨radius, radiusPos, region⟩ := Metric.mem_nhds_iff.mp joint
  have usable : site ∈ FoldedLiftChords.chamber := ⟨⟨member.1.1, inBox.1.2⟩, inBox.2⟩
  obtain ⟨small, smallPos, recover⟩ := FoldedChamberChordCoordinates.parameter_neighborhood usable radiusPos
  have pv : position base foot = placed rot axis (point center site) := ps _ inBox.1 _ inBox.2 _ _ unit foot rfl
  have nv : variation base normal foot = placed rot axis (normalAt center site) := ns _ inBox.1 _ inBox.2 _ _ unit foot rfl
  filter_upwards [ball_mem_nhds foot smallPos] with other close
  obtain ⟨beta, hb, label, hl, rot', axis', unit', equal⟩ := coverage dim positive other
  let next := (beta,label)
  have nextIn : next ∈ PhysicalChamberOrbitChords.box := ⟨hb, hl⟩
  have refLe := FoldedChamberChordCoordinates.reference_chord_le rot' rot unit' unit nextIn inBox
  change other.val = source rot' axis' (reference next) at equal
  rw [← equal] at refLe
  have refClose : dist (reference next) (reference site) < small := refLe.trans_lt close
  have conditions := region (show next ∈ ball site radius from (recover next nextIn refClose).2)
  have pn : position base other = placed rot' axis' (point center next) := ps _ hb _ hl _ _ unit' other equal
  have nn : variation base normal other = placed rot' axis' (normalAt center next) := ns _ hb _ hl _ _ unit' other equal
  change dist (variation base normal other) (variation base normal foot) ≤ 48 * dist (position base other) (position base foot)
  rw [pv, nv, pn, nn]
  exact FoldedNormalOrbitComparison.transfer rot' rot unit' unit (by norm_num) (sections next conditions.1).1 localData.1 conditions.2

theorem cartan_folded_base_normal_shape_bound : Cartan.Spec.cartan_folded_base_normal_shape_bound := by
  intro coverage dim center allowed bounds base normal emb ps ns
  have positive : 0 < dim := by rcases allowed with rfl | rfl <;> decide
  let _ : NeZero dim := ⟨positive.ne'⟩
  have sm := ambient_smooth emb
  have dense := dense_samples coverage positive
  apply extend_dense (sm.2.of_le (by norm_num)) (sm.1.of_le (by norm_num)) dense
  rintro _ ⟨rot, axis, unit, site, member, rfl⟩ vel
  apply bound_of_chords (sm.2.contMDiffAt.mdifferentiableAt (by norm_num)) (sm.1.contMDiffAt.mdifferentiableAt (by norm_num)) _ vel
  exact sample_chords coverage positive ps ns (fun _ h => signed_estimate center
    (fun _ hi => regular_estimate bounds emb ps ns hi) h) rot axis unit member

end Cartan.Proof
