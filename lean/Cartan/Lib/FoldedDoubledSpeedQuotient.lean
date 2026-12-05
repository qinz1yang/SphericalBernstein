import Cartan.Lib.RoundRayReadoutPairing
import Cartan.Lib.FoldedGateSpeedTransfer
import Cartan.Lib.FoldedPhysicalRayReadout
import Cartan.Lib.FoldedLiftedGraphSamples
import Cartan.Lib.FoldedDoubledRaySamples
import Cartan.Lib.FoldedDefiningMeridianRays
import Cartan.Lib.CylinderLiftDefining

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedDoubledSpeedQuotient

open Folded SharpContinuation FoldedCenterPreparation AngularCylinder FoldedDoubledRayAtlas
  FoldedPhysicalRayReadout FoldedLiftedGraphSamples FoldedLevelRayCalculus

set_option maxHeartbeats 1500000

variable {dim : ℕ} {data : MovingData} {rows : BandRows} {ray : RayMap}
  {height : Field ℝ} {lift : Point 5 → ℝ}

theorem model_location {param : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}
    (positive : 0 < param) (forward : Forward param sectionMap ray) (height : Field ℝ)
    (time label : ℝ) (valid : label ∈ labels) (small : |height time label| < 1 / 2^22)
    (rotation : FoldedBindingDisk.Rotation) (axis : Vec dim) :
    act rotation 1 (meridianPoint axis (FoldedLogMeridianModel.model param sectionMap height time label)) =
      Cylinder.location (clock param time) (ray (clock param time, sourceDirection rotation label, height time label)) axis := by
  rw [forward.regular time label valid rotation (clock param time) (abs_of_pos (clock_pos positive time)) _ small]
  exact FoldedDefiningMeridianRays.graph_location positive sectionMap height time label rotation axis

theorem readout_zero {force phase map} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) (forward : Forward (parameter dim) (roundSection data rows) ray)
    (coords : Coordinates ray) (solution : Solution dim (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) (values : HeightValues (parameter dim) height lift)
    {point : Vec (dim+6)} (member : point ∈ Round.inSpace (range map)) (cont : ContinuousAt (readout dim coords lift) point) :
    readout dim coords lift point = 0 := by
  obtain ⟨target, image, rfl⟩ := member
  rw [solution.image] at image
  change target ∈ closure (FoldedEndpointOrbitClosure.samples dim _) at image
  apply isClosed_singleton.mem_of_frequently_of_tendsto _ (cont.tendsto.comp continuous_subtype_val.continuousAt.tendsto)
  apply (mem_closure_iff_frequently.mp image).mono
  rintro sample ⟨beta, inside, label, valid, axis, unit, rotation, placed⟩
  let param := parameter dim
  let sectionMap := roundSection data rows
  let time := FoldedEndpointRadialWeights.logRadius (sectionMap beta label 2)
  let station := clock param time
  let amount := height time label
  have small : |amount| < 1 / 2^22 := (gate.1 time label valid).trans_lt (by norm_num)
  have eqn := FoldedLogMeridianModel.sample_eq positive tube buffer height inside valid
  have located := model_location positive forward height time label valid small rotation axis
  have value := values.regular time label valid rotation station (abs_of_pos (clock_pos positive time)) 1 zero_lt_one
  rw [one_smul] at value
  have laws := coords.reads station label valid rotation amount small
  change readout dim coords lift sample.val = 0
  rw [placed, eqn, located, readout, projection_location unit, abs_of_pos (clock_pos positive time)]
  exact sub_eq_zero.mpr (laws.2.2.1.trans ((congrArg lift laws.2.2.2).trans value).symm)

def vertical (axis : Vec dim) (ray : RayMap) (site : Point 5 × ℝ) :=
  fderiv ℝ (placement axis ray) site (0,1)

theorem vertical_rate (axis : Vec dim) {param sectionMap} (forward : Forward param sectionMap ray)
    {base : Point 5} (member : base ∈ puncturedBase) (amount : ℝ) :
    HasDerivAt (fun step => placement axis ray (base,step)) (vertical axis ray (base,amount)) amount :=
  ((placement_smooth axis forward member amount).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt amount
    ((hasDerivAt_const amount base).prodMk (hasDerivAt_id amount))

theorem pairing_ne {force phase map} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) (forward : Forward (parameter dim) (roundSection data rows) ray)
    (coords : Coordinates ray) (solution : Solution dim (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) (values : HeightValues (parameter dim) height lift)
    (lip : LocallyLipschitzOn puncturedBase lift) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {normal} (surface : FoldedGateNormalChart.SignedHypersurface dim (range map) normal)
    {base : Point 5} (member : base ∈ puncturedBase) :
    ⟪vertical axis ray (base,lift base), normal (placement axis ray (base,lift base))⟫_ℝ ≠ 0 := by
  let path := fun step => placement axis ray (base,step)
  let focus := path (lift base)
  have nonzero : base.2 ≠ 0 := member
  have onGraph := placement_mem solution positive tube buffer forward coords gate values lip unit base.1 nonzero
  obtain ⟨patch, valid⟩ := surface.closed.2.2 focus onGraph
  obtain ⟨heightBound, sameLift⟩ := height_data positive gate values lip base.1 nonzero
  have small : |lift base| < 1 / 2^22 := heightBound.trans_lt (by norm_num)
  have band : ∀ᶠ step in 𝓝 (lift base), |step| < 1 / 2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have du : ‖direction base.2‖ = 1 := NormedSpace.norm_normalize nonzero
  have proj (step : ℝ) : projection dim (path step) = (|base.1|, ray (|base.1|,direction base.2,step)) := by
    rw [show path step = Cylinder.location base.1 (ray (base.1, direction base.2,step)) axis from rfl, projection_location unit]
    rcases abs_choice base.1 with equal | equal
    · rw [equal]
    · rw [equal, forward.even]
  have laws (step : ℝ) (allowed : |step| < 1 / 2^22) := unit_reads coords du |base.1| step allowed
  have rawInside : (raw dim focus).1 < 1 := by
    dsimp only [focus,path,placement]
    rw [raw_location unit]; exact Real.abs_tanh_lt_one _
  have tubeMem : projection dim focus ∈ coords.tube := by
    rw [show focus = path (lift base) from rfl, proj]; exact (laws _ small).1
  obtain ⟨constant, region, near, bound⟩ := readout_lipschitz coords lip rawInside tubeMem
  apply RoundRayReadoutPairing.normal_pair_ne_zero surface.unit (path := path) (vertical_rate axis forward member _) _ valid near bound
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr near)] with point belongs around
    exact readout_zero positive tube buffer forward coords solution gate values belongs
      (bound.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp around))
  · filter_upwards [band] with step allowed
    rw [readout, proj, (laws step allowed).2.2.1, (laws step allowed).2.2.2, sameLift]
  · filter_upwards [band] with step allowed
    exact Cylinder.norm_location base.1 (unit_reads coords du base.1 step allowed).2.1 unit

def quotient (axis : Vec dim) (ray : RayMap) (lift : Point 5 → ℝ)
    (normal : Vec (dim+6) → Vec (dim+6)) (speed : Vec (dim+6) → ℝ) (base : Point 5) :=
  let site := (base,lift base)
  speed (placement axis ray site) / ⟪vertical axis ray site, normal (placement axis ray site)⟫_ℝ

theorem quotient_smooth {force phase map} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) (forward : Forward (parameter dim) (roundSection data rows) ray)
    (coords : Coordinates ray) (solution : Solution dim (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) (values : HeightValues (parameter dim) height lift)
    (lip : LocallyLipschitzOn puncturedBase lift) (regular : ContDiffOn ℝ ∞ lift puncturedBase)
    {axis : Vec dim} (unit : ‖axis‖ = 1) {normal} (surface : FoldedGateNormalChart.SignedHypersurface dim (range map) normal)
    {speed} (smoothSpeed : Round.SmoothAlong (dim+4) (Round.inSpace (range map)) speed)
    {base : Point 5} (member : base ∈ puncturedBase) : ContDiffAt ℝ ∞ (quotient axis ray lift normal speed) base := by
  let sample := fun point => (point,lift point)
  let graph := placement axis ray ∘ sample
  have smoothSample : ContDiffAt ℝ ∞ sample base := contDiffAt_id.prodMk (regular.contDiffAt (punctured_open.mem_nhds member))
  have tubeSmooth := placement_smooth axis forward member (lift base)
  have smoothGraph : ContDiffAt ℝ ∞ graph base := tubeSmooth.comp base smoothSample
  have inside : ∀ᶠ point in 𝓝 base, graph point ∈ Round.inSpace (range map) := by
    filter_upwards [punctured_open.mem_nhds member] with point good
    exact placement_mem solution positive tube buffer forward coords gate values lip unit point.1 good
  have numerator := RoundRayReadoutPairing.smoothAlong_comp surface.closed.2.2 smoothSpeed smoothGraph inside
  have smoothNormal := RoundRayReadoutPairing.smoothAlong_comp surface.closed.2.2 surface.unit.1 smoothGraph inside
  have verticalSmooth : ContDiffAt ℝ ∞ (vertical axis ray) (sample base) :=
    (tubeSmooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact numerator.div (((verticalSmooth.comp base smoothSample).inner ℝ smoothNormal))
    (pairing_ne positive tube buffer forward coords solution gate values lip unit surface member)

theorem quotient_reads {force phase map} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) (forward : Forward (parameter dim) (roundSection data rows) ray)
    (coords : Coordinates ray) (solution : Solution dim (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) (values : HeightValues (parameter dim) height lift)
    (lip : LocallyLipschitzOn puncturedBase lift) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {normal} (surface : FoldedGateNormalChart.SignedHypersurface dim (range map) normal) {speed angular}
    (rep : FoldedGateSpeedTransfer.Represents dim (roundSection data rows) height normal speed angular)
    (time label : ℝ) (valid : label ∈ labels) :
    angular time label = quotient axis ray lift normal speed (clock (parameter dim) time, sourceDirection 1 label) := by
  let param := parameter dim
  let sectionMap := roundSection data rows
  let base := (clock param time, sourceDirection 1 label)
  have member : base ∈ puncturedBase := FoldedDoubledRaySamples.source_ne_zero 1 label
  have du := FoldedDoubledRaySamples.source_unit 1 label
  have liftEq : lift base = height time label := by
    simpa only [base,one_smul] using values.regular time label valid 1 (clock param time)
      (abs_of_pos (clock_pos positive time)) 1 zero_lt_one
  have loc (field : Field ℝ) (small : |field time label| < 1 / 2^22) :
      meridianPoint axis (FoldedLogMeridianModel.model param sectionMap field time label) =
        placement axis ray (base,field time label) := by
    simpa only [FoldedOrbitSymmetries.act_identity, placement, base, direction, du, inv_one, one_smul] using
      model_location positive forward field time label valid small 1 axis
  have small : |height time label| < 1 / 2^22 := (gate.1 time label valid).trans_lt (by norm_num)
  have eqPath : (fun amount => meridianPoint axis (FoldedLogMeridianModel.model param sectionMap
      (fun _ _ => amount) time label)) =ᶠ[𝓝 (height time label)] fun amount => placement axis ray (base,amount) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const small] with amount good
    exact loc (fun _ _ => amount) good
  have equation := rep time label valid axis unit
  change speed _ = angular time label * ⟪deriv _ _, normal _⟫_ℝ at equation
  rw [eqPath.deriv_eq, (vertical_rate axis forward member _).deriv, loc height small, ← liftEq] at equation
  apply (eq_div_iff (pairing_ne positive tube buffer forward coords solution gate values lip unit surface member)).mpr
  exact equation.symm

end Cartan.FoldedDoubledSpeedQuotient
