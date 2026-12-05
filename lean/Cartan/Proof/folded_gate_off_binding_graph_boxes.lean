import Cartan.Spec.folded_gate_off_binding_graph_boxes
import Cartan.Lib.OffBindingCenteredBox
import Cartan.Lib.OffBindingGateProjection
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates
import Cartan.Proof.folded_closed_gate_lipschitz_orbit_height
import Cartan.Proof.folded_embedded_orbit_height_smooth

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedDoubledRayAtlas FoldedGateImages
  FoldedGateSheetLimits OffBindingCenteredBox OffBindingUniformHeights OffBindingPhysicalRays
  OffBindingPhysicalAxes FoldedSheetOrbitLocalization OuterBufferedRayProjection

set_option maxHeartbeats 1800000

attribute [local irreducible] roundSection physicalAngularGraph

private theorem box_membership {dim : ℕ} (large : 1 ≤ dim) {moving : MovingData} {rows : BandRows}
    (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows)) {ray : RayMap} (forward : Forward (parameter dim) (roundSection moving rows) ray)
    (chart : Coordinates ray) (foot : Foot dim) {force time map height} (sol : Solution dim (roundSection moving rows) force time map height)
    (jet : ClosedJet (parameter dim) (roundSection moving rows) height) {lift : AngularCylinder.Point 5 → ℝ}
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    (base : Vec (dim+4)) (amp : ℝ) (width : amp ∈ OffBindingBoxWindows.band) :
    foot.place ray (base,amp) ∈ Round.inSpace (range map) ↔ amp = graphHeight foot.axis foot.input lift base := by
  let vec := foot.axis base
  let input := foot.input base
  have unit : ‖input‖ = 1 := foot.unit base
  have nz := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  obtain ⟨unitPoint, dom, _, _, distEq, footEq⟩ := put_reads chart vec unit (Foot.small width)
  let point : Sphere (dim+5) := ⟨put ray (vec,input,amp/scale),mem_sphere_zero_iff_norm.mpr unitPoint⟩
  constructor
  · rintro ⟨query, member, equal⟩
    have onMap : point ∈ range map := (show query = point from Subtype.ext equal) ▸ member
    have pos : 0 < pointRadius point := norm_pos_iff.mpr dom.1
    have level := OffBindingGateProjection.projected_level positive tube buffer forward chart jet values lip.continuousOn
      (sol.image ▸ onMap) pos
    have projEq : project point = view point.val := sphere_projection large point pos
    rw [projEq] at level
    change chart.distance (view point.val) = amp / scale at distEq
    change chart.foot (view point.val) = (clock vec,input) at footEq
    rw [distEq, footEq] at level
    change amp = scale * lift (clock vec,input)
    rw [← level]
    field_simp [scale_pos.ne']
  · rintro rfl
    obtain ⟨axis, unitAxis, locate⟩ := pack_location large vec
    have placed := FoldedLiftedGraphSamples.placement_mem sol positive tube buffer forward chart jet values lip unitAxis
      (clock vec) (matrix := input) nz
    change Cylinder.location (clock vec) (ray (clock vec, direction input, lift (clock vec,input))) axis ∈ _ at placed
    rw [direction, unit, inv_one, one_smul] at placed
    change pack vec (ray (clock vec,input, (scale * lift (clock vec,input)) / scale)) ∈ _
    rwa [mul_div_cancel_left₀ _ scale_pos.ne', locate]

theorem folded_gate_off_binding_graph_boxes : Cartan.Spec.folded_gate_off_binding_graph_boxes := by
  classical
  intro moving dim large param tube rows cap sectionMap buffer force modulus states limit gate converges point member off
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters large).1
  have dimPos : 1 ≤ dim := by omega
  obtain ⟨ray, forward⟩ := folded_doubled_forward_orbit_rays moving param positive tube rows cap buffer
  obtain ⟨chart⟩ := folded_doubled_inverse_ray_coordinates moving param positive tube rows cap buffer ray forward
  choose maps heights solutions jets images using fun idx => (gate idx : ∃ map height,
    Solution dim sectionMap force (states idx).1 map height ∧ ClosedJet param sectionMap height ∧ range map = ((states idx).2 : Set _))
  choose lifts values lips using fun idx => folded_closed_gate_lipschitz_orbit_height moving dim large tube rows cap buffer force
    (states idx).1 (states idx).1.property (maps idx) (heights idx) (solutions idx) (jets idx)
  have liftReg := fun idx => folded_embedded_orbit_height_smooth moving dim large tube rows cap buffer ray forward chart force
    (states idx).1 (states idx).1.property (maps idx) (heights idx) (solutions idx) (jets idx) (lifts idx) (values idx) (lips idx)
  have pointPos := positive_of_off_binding off
  have inFamily := OffBindingGateProjection.limit_family positive tube buffer forward gate converges member pointPos
  have projected : project point = view point.val := sphere_projection dimPos point pointPos
  have inTube : point.val ∈ domain chart dim := ⟨norm_pos_iff.mp pointPos, projected ▸ OuterBufferedRayNeighborhood.innerFamily_subset chart inFamily⟩
  obtain ⟨unitMat, _, _⟩ := put_recovers chart inTube
  obtain ⟨stereo, inStereo⟩ := OffBindingMatrixStereo.chart_at ⟨matrix chart point.val, mem_sphere_zero_iff_norm.mpr unitMat⟩
  let foot : Foot dim := ⟨stereo,(ratio point.val,stereo.get (matrix chart point.val))⟩
  let localChart := foot.toChart chart dimPos forward
  have atOrigin : (localChart.read point.val).1 = 0 := by
    change (AxialMeridianStretch.blocks dim 4).symm (foot.origin - foot.origin) = 0
    rw [sub_self, map_zero]
  obtain ⟨bound, slopes⟩ := common_slope positive foot.axis_smooth foot.input_smooth foot.unit values lips (by
    intro top ht
    obtain ⟨constant, allHeights⟩ := modulus top ht
    exact ⟨constant, fun idx => allHeights _ (states idx).1.property _ _ (solutions idx) (jets idx)⟩)
  obtain ⟨window, regionEq, present⟩ := localChart.graph_window
  refine ⟨localChart.box, window, fun idx => graphHeight foot.axis foot.input (lifts idx), bound, ?_, ?_⟩
  · rw [regionEq]
    refine ⟨⟨inTube,inStereo⟩, ?_⟩
    rw [atOrigin]
    exact mem_ball_self (by norm_num)
  · intro idx
    apply present
    · exact (smooth_height dimPos foot.axis_smooth foot.input_smooth foot.unit (values idx) (liftReg idx)).contDiffOn
    · intro base _
      have data := FoldedLiftedGraphSamples.height_data positive (jets idx) (values idx) (lips idx) (clock (foot.axis base))
        (matrix := foot.input base) (norm_ne_zero_iff.mp ((foot.unit base).trans_ne one_ne_zero))
      change |scale * lifts idx (clock (foot.axis base), foot.input base)| ≤ 1
      rw [abs_mul, abs_of_pos scale_pos]
      exact (mul_le_mul_of_nonneg_left data.1 scale_pos.le).trans_eq (by norm_num [scale])
    · exact slopes idx
    · intro base _ amp inside
      rw [← images idx]
      exact box_membership dimPos positive tube buffer forward chart foot (solutions idx) (jets idx) (values idx) (lips idx) base amp inside

end Cartan.Proof
