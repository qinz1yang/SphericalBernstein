import Cartan.Lib.FoldedGateHeightRanges
import Cartan.Lib.FoldedEulerGraphLagrangian
import Cartan.Lib.FoldedLiftedGraphSamples
import Cartan.Lib.FoldedPhysicalRayReadout
import Cartan.Lib.FoldedSourceDirectionLabel
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff NNReal

namespace Cartan.FoldedGateLimitReadout

open Folded SharpContinuation FoldedCenterPreparation FoldedGateHeightSubsequence FoldedLogMeridianModel
  FoldedLogOrbitPatches FoldedEulerGraphLagrangian AngularCylinder Cylinder FoldedSharpLevelCoordinates
  FoldedDoubledRayAtlas FoldedPhysicalRayReadout FoldedLiftedGraphSamples

set_option maxHeartbeats 1200000

def place {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4)) (axis : Vec dim) (point : Plane × ℝ) :=
  meridianPoint axis (tubeMap param sectionMap point)

attribute [local irreducible] roundSection sectionSlice meridianPoint orbitRay

theorem place_smooth {moving : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1)
    {site : Plane} (inside : site.2 ∈ Ioo 0 (Real.pi / 6)) (angle : ℝ) :
    ContDiffAt ℝ ∞ (place param (roundSection moving rows) axis) (site, angle) :=
  (PhysicalGraphPlacement.meridian axis unit).toContinuousLinearMap.contDiff.contDiffAt.comp _
    (tube_regular hp tube regular buffer ⟨trivial, inside⟩ angle)

theorem incidence {moving : MovingData} {dim : ℕ} {rows : BandRows} (hp : 0 < parameter dim)
    (tube : BufferedTube moving (parameter dim)) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {axis : Vec dim} (unit : ‖axis‖ = 1)
    (height : Field ℝ) {site : Plane} (valid : site.2 ∈ labels) :
    place (parameter dim) (roundSection moving rows) axis (site, uncurry height site) ∈
      Round.inSpace (graphRange dim (roundSection moving rows) height) := by
  let sectionMap := roundSection moving rows
  let sample := uncurry (model (parameter dim) sectionMap height) site
  have norm : ‖sample‖ = 1 := model_unit hp tube regular buffer height site ⟨trivial, valid⟩
  have sphereMem : meridianPoint axis sample ∈ Metric.sphere (0 : Vec (dim + 6)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact ((PhysicalGraphPlacement.meridian axis unit).norm_map sample).trans norm
  refine ⟨⟨meridianPoint axis sample, sphereMem⟩, ?_, rfl⟩
  rw [graph_closure hp tube buffer]
  exact subset_closure ⟨site, ⟨trivial, valid⟩, axis, unit, 1, (FoldedOrbitSymmetries.act_identity _).symm⟩

theorem location_model {moving : MovingData} {dim : ℕ} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube moving param) (buffer : SectionBuffer (roundSection moving rows)) (axis : Vec dim)
    (rotation : FoldedBindingDisk.Rotation) (field : Field ℝ) (time : ℝ) {label : ℝ} (valid : label ∈ labels) :
    location (stripTime param (Real.exp time)) (orbitRay (roundSection moving rows) rotation time label (field time label)) axis =
      act rotation 1 (meridianPoint axis (model param (roundSection moving rows) field time label)) := by
  let sectionMap := roundSection moving rows
  let beta := sectionBeta sectionMap time label
  obtain ⟨inside, _, level⟩ := FoldedSquareInverse.sectionBeta_facts buffer time valid
  rw [(model_eq_sample hp tube buffer field time valid).2]
  exact meridian_location field hp axis rotation beta label time
    (FoldedMeridianUndilation.roundSection_unit moving rows tube valid) (FoldedEndpointRadialWeights.source_entry buffer inside valid) level

theorem transverse_readout {moving : MovingData} {dim : ℕ} {rows : BandRows} (hp : 0 < parameter dim)
    (tube : BufferedTube moving (parameter dim)) (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ}
    (size : ∀ time label, label ∈ labels → |height time label| ≤ 1 / 2 ^ 23)
    {value : Plane → ℝ} (lip : LocallyLipschitz value) (represented : ∀ time label, height time label = value (Real.exp time, label)) :
    ∃ read : Vec (dim + 6) → ℝ, ∀ (axis : Vec dim), ‖axis‖ = 1 → ∀ site : Plane, site.2 ∈ labels →
      let path := place (parameter dim) (roundSection moving rows) axis
      let focus := path (site, uncurry height site)
      LipschitzGerm read focus ∧
      (∀ᶠ point in 𝓝[Round.inSpace (graphRange dim (roundSection moving rows) height)] focus, read point = 0) ∧
      ∀ᶠ amount in 𝓝 (uncurry height site), read (path (site, amount)) = amount - uncurry height site := by
  classical
  let param := parameter dim
  let sectionMap := roundSection moving rows
  obtain ⟨rayMap, forward⟩ := Proof.folded_doubled_forward_orbit_rays moving param hp tube rows cap buffer
  obtain ⟨coords⟩ := Proof.folded_doubled_inverse_ray_coordinates moving param hp tube rows cap buffer rayMap forward
  obtain ⟨angle, angleLip, _, angleReads⟩ := FoldedSourceDirectionLabel.exists_label
  let radial := fun time : ℝ => √param * Real.sinh time
  let lift : Point 5 → ℝ := fun point => value (radial point.1, angle point.2)
  have radialLip : LocallyLipschitz radial := (show ContDiff ℝ 1 radial by dsimp [radial]; fun_prop).locallyLipschitz
  have liftLip : LocallyLipschitz lift := lip.comp ((radialLip.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk
    (angleLip.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz))
  let read := readout dim coords lift
  let frame := fun (axis : Vec dim) (rotation : FoldedBindingDisk.Rotation) (site : Plane) (amount : ℝ) =>
    act rotation 1 (meridianPoint axis (tubeMap param sectionMap (site, amount)))
  have rayReads (axis : Vec dim) (unit : ‖axis‖ = 1) (rotation : FoldedBindingDisk.Rotation)
      (site : Plane) (valid : site.2 ∈ labels) (amount : ℝ) (small : |amount| < 1 / 2 ^ 22) :
      let point := frame axis rotation site amount
      (raw dim point).1 < 1 ∧ projection dim point ∈ coords.tube ∧ read point = amount - uncurry height site := by
    let clock := stripTime param (Real.exp site.1)
    have pos : 0 < clock := BindingLevelPhysicalSamples.strip_positive hp _
    have clockEq : |clock| = clock := abs_of_pos pos
    have radiusEq : radial clock = Real.exp site.1 := by
      have nz : param ≠ 0 := hp.ne'
      simp only [radial, clock, stripTime, ite_eq_right nz, Real.sinh_arsinh]
      field_simp [(show √param ≠ 0 from (Real.sqrt_pos.mpr hp).ne')]
    have law := coords.reads clock site.2 valid rotation amount small
    have forwardAt := forward.regular site.1 site.2 valid rotation clock clockEq amount small
    have loc : frame axis rotation site amount = location clock (orbitRay sectionMap rotation site.1 site.2 amount) axis :=
      (location_model hp tube buffer axis rotation (fun _ _ => amount) site.1 valid).symm
    dsimp only
    rw [loc, raw_location unit, projection_location unit, clockEq, ← forwardAt]
    refine ⟨Real.abs_tanh_lt_one _, law.1, ?_⟩
    rw [show read = readout dim coords lift from rfl, readout, projection_location unit, clockEq,
      law.2.2.1, law.2.2.2]
    simp only [lift, radiusEq, angleReads _ valid, uncurry, represented]
  have vanishes {target : Sphere (dim + 5)} (member : target ∈ graphRange dim sectionMap height)
      (continuous : ContinuousAt read target.val) : read target.val = 0 := by
    rw [graph_closure hp tube buffer] at member
    have often := mem_closure_iff_frequently.mp member
    apply isClosed_singleton.mem_of_frequently_of_tendsto (s := ({0} : Set ℝ)) _
      (continuous.tendsto.comp continuous_subtype_val.continuousAt.tendsto)
    exact often.mono (fun sample ⟨site, valid, axis, unit, rotation, placed⟩ => by
      change read sample.val = 0
      rw [placed]
      have small := (size site.1 site.2 valid.2).trans_lt (by norm_num : (1 / 2 ^ 23 : ℝ) < 1 / 2 ^ 22)
      exact (rayReads axis unit rotation site valid.2 (uncurry height site) small).2.2.trans (sub_self _))
  refine ⟨read, ?_⟩
  intro axis unit site valid path focus
  have same (amount : ℝ) : frame axis 1 site amount = path (site, amount) := FoldedOrbitSymmetries.act_identity _
  have small := (size site.1 site.2 valid).trans_lt (by norm_num : (1 / 2 ^ 23 : ℝ) < 1 / 2 ^ 22)
  have atFocus := rayReads axis unit 1 site valid _ small
  rw [same] at atFocus
  have germ : LipschitzGerm read focus := readout_lipschitz coords liftLip.locallyLipschitzOn atFocus.1 atFocus.2.1
  refine ⟨germ, ?_, ?_⟩
  · obtain ⟨constant, region, near, bound⟩ := germ
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr near)] with point mem interior
    obtain ⟨target, member, rfl⟩ := mem
    exact vanishes member (bound.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp interior))
  · filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const small] with amount inside
    exact same amount ▸ (rayReads axis unit 1 site valid amount inside).2.2

end Cartan.FoldedGateLimitReadout
