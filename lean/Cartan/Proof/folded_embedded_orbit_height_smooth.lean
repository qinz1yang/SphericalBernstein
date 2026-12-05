import Cartan.Spec.folded_embedded_orbit_height_smooth
import Cartan.Lib.EmbeddedGraphLipschitzReadout
import Cartan.Lib.FoldedLiftedGraphSamples
import Cartan.Lib.FoldedPhysicalRayReadout
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder SharpContinuation Folded FoldedCenterPreparation FoldedDoubledRayAtlas
  FoldedSharpLevelCoordinates FoldedPhysicalRayReadout FoldedLiftedGraphSamples Cylinder
  FoldedEndpointRadialWeights

set_option maxHeartbeats 1600000

attribute [local irreducible] orbitRay roundSection physicalAngularGraph sectionBeta meridianPoint

private theorem readout_on_sample {dim : ℕ} {data : MovingData} {rows : BandRows} {ray : RayMap}
    (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) (forward : Forward (parameter dim) (roundSection data rows) ray)
    (coords : Coordinates ray) {height : Field ℝ} (gate : ClosedJet (parameter dim) (roundSection data rows) height)
    {lift : Point 5 → ℝ} (values : HeightValues (parameter dim) height lift) {target : Sphere (dim+5)}
    (sample : target ∈ FoldedEndpointOrbitClosure.samples dim (physicalAngularGraph (parameter dim) (roundSection data rows) height)) :
    readout dim coords lift target.val = 0 := by
  obtain ⟨beta, inside, label, valid, axis, unit, rotation, placed⟩ := sample
  let sectionMap := roundSection data rows
  let entry := sectionMap beta label 2
  let logq := logRadius entry
  let time := stripTime (parameter dim) (Real.exp logq)
  let amount := height logq label
  have inEntry : entry ∈ Ioo 0 1 := source_entry buffer inside valid
  have level : entry^2 = FoldedSlice.targetLevel logq := by
    exact (congrArg (fun value : ℝ => value^2) (FoldedTestPackedPath.axis_log inEntry).symm).trans
      (FoldedPhysicalParallelCoordinates.timeAxis_sq logq)
  have locationEq := meridian_location height positive axis rotation beta label logq
    (FoldedMeridianUndilation.roundSection_unit data rows tube valid) inEntry level
  have positiveTime : 0 < time := BindingLevelPhysicalSamples.strip_positive positive logq
  have small : |amount| < 1 / 2^22 := (gate.1 logq label valid).trans_lt (by norm_num)
  have rayEq := forward.regular logq label valid rotation time (abs_of_pos positiveTime) amount small
  let input := sourceDirection rotation label
  let angle := ray (time, input, amount)
  have targetEq : target.val = location time angle axis := placed.trans (locationEq.symm.trans
    (congrArg (fun vec => location time vec axis) rayEq.symm))
  have coord := coords.reads time label valid rotation amount small
  have distance : coords.distance (time, angle) = amount := coord.2.2.1
  have foot : coords.foot (time, angle) = (time, input) := coord.2.2.2
  have liftEq := values.regular logq label valid rotation time (abs_of_pos positiveTime) 1 zero_lt_one
  rw [one_smul] at liftEq
  rw [targetEq, readout, projection_location unit, abs_of_pos positiveTime, distance, foot, liftEq]
  exact sub_self _

private theorem readout_on_image {dim : ℕ} {data : MovingData} {rows : BandRows} {ray : RayMap}
    (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim)) (buffer : SectionBuffer (roundSection data rows))
    (forward : Forward (parameter dim) (roundSection data rows) ray) (coords : Coordinates ray)
    {force phase map height} (solution : Solution dim (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) {lift : Point 5 → ℝ}
    (values : HeightValues (parameter dim) height lift) {point : Vec (dim+6)}
    (member : point ∈ Round.inSpace (range map)) (cont : ContinuousAt (readout dim coords lift) point) :
    readout dim coords lift point = 0 := by
  obtain ⟨target, image, rfl⟩ := member
  rw [solution.image] at image
  change target ∈ closure (FoldedEndpointOrbitClosure.samples dim _) at image
  have often : ∃ᶠ sample in 𝓝 target, readout dim coords lift sample.val ∈ ({0} : Set ℝ) :=
    (mem_closure_iff_frequently.mp image).mono fun _ member => readout_on_sample positive tube buffer forward coords gate values member
  exact isClosed_singleton.mem_of_frequently_of_tendsto often (cont.tendsto.comp continuous_subtype_val.continuousAt.tendsto)

theorem folded_embedded_orbit_height_smooth : Cartan.Spec.folded_embedded_orbit_height_smooth := by
  intro data dim large param tube rows _ sectionMap buffer ray forward coords force phase _ map height solution gate lift values lip point member
  have positive : 0 < parameter dim := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  have nonzero : point.2 ≠ 0 := member
  have graph : ∀ᶠ other : Point 5 in 𝓝 point, placement axis ray (other, lift other) ∈ Round.inSpace (range map) := by
    filter_upwards [punctured_open.mem_nhds member] with other inside
    exact placement_mem solution positive tube buffer forward coords gate values lip unit other.1 inside
  let focus := placement axis ray (point, lift point)
  have surfacePoint : focus ∈ Round.inSpace (range map) := graph.self_of_nhds
  let _ : Nonempty (Sphere (dim+4)) := by
    obtain ⟨_, ⟨source, _⟩, _⟩ := surfacePoint
    exact ⟨source⟩
  obtain ⟨patch, valid⟩ := (RoundVar.closedSurface_of_embedding _ _ map solution.embedding).2.2 focus surfacePoint
  have hu : ‖direction point.2‖ = 1 := NormedSpace.norm_normalize nonzero
  obtain ⟨heightBound, radialEq⟩ := height_data positive gate values lip point.1 nonzero
  have small : |lift point| < 1 / 2^22 := heightBound.trans_lt (by norm_num)
  have even (amount : ℝ) : ray (|point.1|, direction point.2, amount) = ray (point.1, direction point.2, amount) := by
    rcases abs_choice point.1 with eq | eq
    · rw [eq]
    · rw [eq, forward.even]
  have laws (amount : ℝ) (band : |amount| < 1 / 2^22) := unit_reads coords hu |point.1| amount band
  have projected (amount : ℝ) : projection dim (placement axis ray (point, amount)) =
      (|point.1|, ray (|point.1|, direction point.2, amount)) := by
    rw [placement, projection_location unit, even]
  have locationInside : (raw dim focus).1 < 1 := by
    dsimp only [focus, placement]
    rw [raw_location unit]
    exact Real.abs_tanh_lt_one _
  have inTube : projection dim focus ∈ coords.tube := by
    rw [show focus = placement axis ray (point, lift point) from rfl, projected]
    exact (laws _ small).1
  obtain ⟨constant, region, near, bound⟩ := readout_lipschitz coords lip locationInside inTube
  apply ContDiffAt.contDiffWithinAt
  apply EmbeddedGraphLipschitzReadout.smooth_of_patch (regular := placement_smooth axis forward nonzero _) (continuous := lift_cont lip nonzero)
    (graph := graph) (chart := valid) (near := near) (bound := bound)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr near)] with next onSurface interior
    exact readout_on_image positive tube buffer forward coords solution gate values onSurface
      (bound.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp interior))
  · have smallNear : ∀ᶠ amount in 𝓝 (lift point), |amount| < 1 / 2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const small
    filter_upwards [smallNear] with amount band
    rw [readout, projected, (laws amount band).2.2.1, (laws amount band).2.2.2, radialEq]

end Cartan.Proof
