import Cartan.Lib.PhysicalOffsetRegularChords
import Cartan.Lib.FoldedReflectionBinding

noncomputable section

open Set Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace Cartan.PhysicalOffsetGlobalShape

open PhysicalTubeTransfer PhysicalChamberForms PhysicalChamberOrbitChords PhysicalChamberOrbitSigns
  PhysicalOffsetRegularChords PhysicalOffsetSampleCoordinates PhysicalOffsetChordDifferential
  FoldedLabelReflection

theorem physical_angle_neg (center : PhysicalCenter) (beta label : ℝ) :
    physicalAngle center beta (-label) = -physicalAngle center beta label := by
  simp only [physicalAngle, mul_neg, Real.sin_neg, neg_sq, seed_neg]
  ring

theorem physical_point_neg (center : PhysicalCenter) (beta label : ℝ) :
    physicalPoint center beta (-label) = mirror (physicalPoint center beta label) := by
  simp only [physicalPoint, physical_angle_neg, physicalFrame, frame_neg, Real.cos_neg, Real.sin_neg,
    neg_smul, smul_neg, neg_neg, mirror_add, mirror_smul]

variable {dim : ℕ} {center : PhysicalCenter} {parametrize : Parametrization dim} {normal : AmbientField dim}

theorem source_reflection (frame : CenterFrame dim center parametrize normal) :
    ∃ flip : Sphere (dim+4) → Sphere (dim+4), Continuous flip ∧
      ∀ foot, parametrize (flip foot) = sigma (parametrize foot) := by
  have existsFoot (foot : Sphere (dim+4)) : ∃ other, parametrize other = sigma (parametrize foot) := by
    change sigma (parametrize foot) ∈ range parametrize
    rw [frame.image]
    exact frame.reflectedImage ▸ mem_image_of_mem sigma (frame.image ▸ mem_range_self foot)
  choose flip flipEq using existsFoot
  refine ⟨flip, frame.embedded.isEmbedding.isInducing.continuous_iff.mpr ?_, flipEq⟩
  have eq : parametrize ∘ flip = sigma ∘ parametrize := funext flipEq
  rw [eq]
  exact (Polar.continuous_sigma dim).comp frame.embedded.contMDiff.continuous

private theorem reflected_control (frame : CenterFrame dim center parametrize normal)
    {flip : Sphere (dim+4) → Sphere (dim+4)} (cont : Continuous flip)
    (flipEq : ∀ foot, parametrize (flip foot) = sigma (parametrize foot)) {foot : Sphere (dim+4)}
    (bound : flip foot ∈ controlled parametrize normal) : foot ∈ controlled parametrize normal := by
  have pos (base : Sphere (dim+4)) : (parametrize (flip base)).val = reflection dim (parametrize base).val :=
    congrArg Subtype.val (flipEq base)
  have nor (base : Sphere (dim+4)) : normal (parametrize (flip base)).val = -reflection dim (normal (parametrize base).val) := by
    rw [pos, frame.reflectedNormal _ ⟨_, frame.image ▸ mem_range_self base, rfl⟩]
  filter_upwards [cont.continuousAt.tendsto.eventually bound] with other hother
  change dist (normal (parametrize (flip other)).val) (normal (parametrize (flip foot)).val) ≤
    67 * dist (parametrize (flip other)).val (parametrize (flip foot)).val at hother
  rw [nor other, nor foot, pos other, pos foot, dist_neg_neg,
    LinearIsometryEquiv.dist_map, LinearIsometryEquiv.dist_map] at hother
  exact hother

theorem negative_sample_control [NeZero dim] (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center) {site : ℝ × ℝ} (member : site ∈ chamber)
    (rot : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) :
    sampleFoot rot unit (site.1, -site.2) ∈ controlled parametrize normal := by
  obtain ⟨flip, cont, flipEq⟩ := source_reflection frame
  let foot := sampleFoot rot unit (site.1, -site.2)
  have negative : (site.1, -site.2) ∈ box := ⟨(mem_box member).1, ⟨by linarith [member.2.2], by linarith [member.2.1, Real.pi_pos]⟩⟩
  obtain ⟨swap, reflected⟩ := FoldedReflectionBinding.reflected_meridian axis (physicalPoint center site.1 (-site.2))
  have mirrorEq : mirror (physicalPoint center site.1 (-site.2)) = physicalPoint center site.1 site.2 := by
    rw [← physical_point_neg, neg_neg]
  have target : (parametrize (flip foot)).val = (parametrize (sampleFoot (rot * swap) unit site)).val := by
    rw [flipEq, sampled_position frame _ unit (mem_box member)]
    change reflection dim (parametrize (sampleFoot rot unit (site.1, -site.2))).val = _
    rw [sampled_position frame _ unit negative, placed, Polar.reflection_act, reflected, mirrorEq,
      Polar.act_act, mul_one]
    rfl
  have feet := frame.embedded.isEmbedding.injective (Subtype.ext target)
  have positive := positive_sample_control frame dimension bounds member (rot * swap) unit
  exact reflected_control frame cont flipEq (feet ▸ positive)

theorem dense_control [NeZero dim] (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center) : Dense (controlled parametrize normal) := by
  have closedBox (pair : ℝ × ℝ) (beta : pair.1 ∈ Icc (0 : ℝ) (Real.pi/2))
      (label : pair.2 ∈ Icc (0 : ℝ) (Real.pi/6)) : pair ∈ closure chamber := by
    rw [chamber, closure_prod_eq, closure_Ioo (by linarith [Real.pi_pos]), closure_Ioo (by linarith [Real.pi_pos])]
    exact ⟨beta, label⟩
  intro foot
  obtain ⟨site, inBox, rot, axis, unit, rfl⟩ := sampled_everywhere (NeZero.pos dim) foot
  have positive : MapsTo (sampleFoot rot unit) chamber (controlled parametrize normal) :=
    fun _ member => positive_sample_control frame dimension bounds member rot unit
  have negative : MapsTo (fun arg : ℝ × ℝ => sampleFoot rot unit (arg.1, -arg.2)) chamber (controlled parametrize normal) :=
    fun _ member => negative_sample_control frame dimension bounds member rot unit
  by_cases sign : 0 ≤ site.2
  · exact map_mem_closure (sampleFoot_continuous rot unit) (closedBox site inBox.1 ⟨sign, inBox.2.2⟩) positive
  · have mirrorCont : Continuous (fun arg : ℝ × ℝ => sampleFoot rot unit (arg.1, -arg.2)) :=
      (sampleFoot_continuous rot unit).comp (continuous_fst.prodMk continuous_snd.neg)
    have member := closedBox (site.1, -site.2) inBox.1 ⟨by change 0 ≤ -site.2; linarith,
      by change -site.2 ≤ Real.pi/6; linarith [inBox.2.1]⟩
    simpa only [neg_neg, Prod.mk.eta] using map_mem_closure mirrorCont member negative

theorem shape_bound [NeZero dim] (frame : CenterFrame dim center parametrize normal)
    (dimension : dim = 4 ∨ dim = 6) (bounds : physicalBounds dim center) : ShapeBound parametrize normal 67 := by
  apply shapeBound_of_dense frame.toNormalEmbedding (dense_control frame dimension bounds)
  intro foot hfoot vel
  apply sphere_differential_of_chords (frame.smoothNormal.mdifferentiableAt (by norm_num)) _ hfoot vel
  exact (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 4)).mdifferentiableAt
    (by norm_num) |>.comp foot (frame.embedded.contMDiff.mdifferentiableAt (by norm_num))

end Cartan.PhysicalOffsetGlobalShape
