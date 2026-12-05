import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.FoldedSlabChartRayLaws
import Cartan.Lib.BindingLevelPhysicalSamples
import Cartan.Lib.FoldedTestPackedPath

noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option maxHeartbeats 1600000

namespace Cartan.FoldedLiftedGraphSamples

open AngularCylinder Folded SharpContinuation FoldedDoubledRayAtlas FoldedSharpLevelCoordinates
  FoldedCenterPreparation FoldedEndpointRadialWeights Cylinder

theorem punctured_open : IsOpen puncturedBase := isOpen_ne_fun continuous_snd continuous_const

theorem lift_cont {lift : Point 5 → ℝ} (lip : LocallyLipschitzOn puncturedBase lift)
    {point : Point 5} (nonzero : point.2 ≠ 0) : ContinuousAt lift point :=
  lip.continuousOn.continuousAt (punctured_open.mem_nhds nonzero)

theorem signed_clock {param time : ℝ} (positive : 0 < param) (away : time ≠ 0) :
    ∃ logq, |time| = stripTime param (Real.exp logq) := by
  have root := Real.sqrt_pos.mpr positive
  have sinhPos := Real.sinh_pos_iff.mpr (abs_pos.mpr away)
  refine ⟨Real.log (√param * Real.sinh |time|), ?_⟩
  rw [Real.exp_log (mul_pos root sinhPos), stripTime, ite_eq_right positive.ne',
    mul_div_cancel_left₀ _ root.ne', Real.arsinh_sinh]

theorem unit_reads {ray : RayMap} (coords : Coordinates ray) {matrix : Vec 5} (unit : ‖matrix‖ = 1)
    (time amount : ℝ) (small : |amount| < 1 / 2^22) :
    let point : Point 6 := (time, ray (time, matrix, amount))
    point ∈ coords.tube ∧ ‖point.2‖ = 1 ∧ coords.distance point = amount ∧ coords.foot point = (time, matrix) := by
  obtain ⟨label, valid, rotation, equality⟩ := FoldedSlabChartRayLaws.direction_presentation unit
  exact equality ▸ coords.reads time label valid rotation amount small

theorem height_data {dim : ℕ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {lift : Point 5 → ℝ}
    (positive : 0 < parameter dim) (gate : ClosedJet (parameter dim) sectionMap height)
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    (time : ℝ) {matrix : Vec 5} (nonzero : matrix ≠ 0) :
    |lift (time, matrix)| ≤ 1 / 2^23 ∧ lift (|time|, direction matrix) = lift (time, matrix) := by
  have unit : ‖direction matrix‖ = 1 := NormedSpace.norm_normalize nonzero
  have dirNe : direction matrix ≠ 0 := norm_ne_zero_iff.mp (unit ▸ one_ne_zero)
  obtain ⟨label, valid, rotation, directionEq⟩ := FoldedSlabChartRayLaws.direction_presentation unit
  change direction matrix = sourceDirection rotation label at directionEq
  have scaleEq : ‖matrix‖ • sourceDirection rotation label = matrix := by
    rw [← directionEq, direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr nonzero), one_smul]
  have regular (other : ℝ) (away : other ≠ 0) :
      |lift (other, matrix)| ≤ 1 / 2^23 ∧ lift (|other|, direction matrix) = lift (other, matrix) := by
    obtain ⟨logq, clock⟩ := signed_clock positive away
    have eq := values.regular logq label valid rotation other clock ‖matrix‖ (norm_pos_iff.mpr nonzero)
    rw [scaleEq] at eq
    have unitEq := values.regular logq label valid rotation |other| (by rwa [abs_abs]) 1 zero_lt_one
    rw [one_smul, ← directionEq] at unitEq
    exact ⟨eq ▸ gate.1 logq label valid, unitEq.trans eq.symm⟩
  have cont : Continuous (fun other : ℝ => lift (other, matrix)) := continuous_iff_continuousAt.mpr fun other =>
    (lift_cont lip (point := (other, matrix)) nonzero).comp (f := fun val : ℝ => (val, matrix)) (continuousAt_id.prodMk continuousAt_const)
  have contDir : Continuous (fun other : ℝ => lift (|other|, direction matrix)) := continuous_iff_continuousAt.mpr fun other =>
    (lift_cont lip (point := (|other|, direction matrix)) dirNe).comp (f := fun val : ℝ => (|val|, direction matrix)) (continuous_abs.continuousAt.prodMk continuousAt_const)
  exact (isClosed_le cont.abs continuous_const |>.inter (isClosed_eq contDir cont)).closure_subset_iff.mpr
    (fun other away => regular other away) ((dense_compl_singleton (0 : ℝ)) time)

def placement {dim : ℕ} (axis : Vec dim) (ray : RayMap) (pair : Point 5 × ℝ) : Vec (dim + 6) :=
  location pair.1.1 (ray (pair.1.1, direction pair.1.2, pair.2)) axis

theorem placement_smooth {dim : ℕ} (axis : Vec dim) {param sectionMap ray}
    (forward : Forward param sectionMap ray) {point : Point 5} (nonzero : point.2 ≠ 0) (amount : ℝ) :
    ContDiffAt ℝ ∞ (placement axis ray) (point, amount) := by
  let site := (point, amount)
  have clock : ContDiffAt ℝ ∞ (fun pair : Point 5 × ℝ => pair.1.1) site := contDiffAt_fst.fst
  have input : ContDiffAt ℝ ∞ (fun pair : Point 5 × ℝ => direction pair.1.2) site :=
    FoldedRoundSectionRegularity.direction_smooth contDiffAt_fst.snd nonzero
  let toRay := fun pair : Point 5 × ℝ => (pair.1.1, direction pair.1.2, pair.2)
  have sourceS : ContDiffAt ℝ ∞ toRay site := clock.prodMk (input.prodMk contDiffAt_snd)
  have nz : direction point.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖direction point.2‖ = 1 from NormedSpace.norm_normalize nonzero]; norm_num)
  have opened : IsOpen {arg : ℝ × Vec 5 × ℝ | arg.2.1 ≠ 0} := isOpen_ne_fun continuous_snd.fst continuous_const
  have rayS := (forward.smooth.contDiffAt (opened.mem_nhds (show toRay site ∈ _ from nz))).comp site sourceS
  have joined := (joinCLM dim 6).contDiff.contDiffAt.comp site
    (((show ContDiffAt ℝ ∞ (fun pair : Point 5 × ℝ => Real.tanh pair.1.1) site from by
      simp only [Real.tanh_eq_sinh_div_cosh]; fun_prop (disch := exact (Real.cosh_pos _).ne')).smul (contDiffAt_const (c := axis))).prodMk
      (((Real.contDiff_cosh.contDiffAt.comp site clock).inv (Real.cosh_pos _).ne').smul rayS))
  change ContDiffAt ℝ ∞ (fun pair : Point 5 × ℝ => Round.join (Real.tanh pair.1.1 • axis)
    ((Real.cosh pair.1.1)⁻¹ • ray (toRay pair))) site
  simpa only [Function.comp_def, joinCLM_apply, Pi.smul_apply', Pi.inv_apply, Prod.fst, Prod.snd] using joined

theorem meridian_location {dim : ℕ} {param : ℝ} {sectionMap : Field (Vec 4)} (height : Field ℝ)
    (positive : 0 < param) (axis : Vec dim) (rotation : FoldedBindingDisk.Rotation) (beta label logq : ℝ)
    (unit : ‖sectionMap beta label‖ = 1) (inside : sectionMap beta label 2 ∈ Ioo 0 1)
    (level : (sectionMap beta label 2)^2 = FoldedSlice.targetLevel logq) :
    let time := stripTime param (Real.exp logq)
    location time (orbitRay sectionMap rotation logq label (height logq label)) axis =
      act rotation 1 (meridianPoint axis (physicalAngularGraph param sectionMap height beta label)) := by
  obtain ⟨axialEq, radiusEq⟩ := BindingLevelPhysicalSamples.physical_weights positive inside level
  have eq := graph_coordinates (param := param) sectionMap height beta label positive unit inside
  dsimp only at eq ⊢
  have logEq : logRadius (sectionMap beta label 2) = logq := BindingDecayMeridianSamples.recover_logq inside.1 level
  rw [logEq, ← axialEq, ← radiusEq] at eq
  rw [eq]
  exact BindingLevelPhysicalSamples.location_sample ..

attribute [local irreducible] orbitRay roundSection physicalAngularGraph sectionBeta meridianPoint

theorem placement_mem {dim : ℕ} {data : MovingData} {rows : BandRows} {force phase map height}
    (solution : Solution dim (roundSection data rows) force phase map height)
    (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) {ray : RayMap}
    (forward : Forward (parameter dim) (roundSection data rows) ray) (coords : Coordinates ray)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) {lift : Point 5 → ℝ}
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    {axis : Vec dim} (unitAxis : ‖axis‖ = 1) (time : ℝ) {matrix : Vec 5} (nonzero : matrix ≠ 0) :
    placement axis ray ((time, matrix), lift (time, matrix)) ∈ Round.inSpace (range map) := by
  let sectionMap := roundSection data rows
  have dirUnit : ‖direction matrix‖ = 1 := NormedSpace.norm_normalize nonzero
  obtain ⟨label, valid, rotation, directionEq⟩ := FoldedSlabChartRayLaws.direction_presentation dirUnit
  change direction matrix = sourceDirection rotation label at directionEq
  have regular (other : ℝ) (away : other ≠ 0) :
      placement axis ray ((other, matrix), lift (other, matrix)) ∈ Round.inSpace (range map) := by
    obtain ⟨logq, clock⟩ := signed_clock positive away
    let amount := height logq label
    have small : |amount| < 1 / 2^22 := (gate.1 logq label valid).trans_lt (by norm_num)
    have eq := values.regular logq label valid rotation other clock ‖matrix‖ (norm_pos_iff.mpr nonzero)
    rw [← directionEq, direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr nonzero), one_smul] at eq
    have onRay := forward.regular logq label valid rotation other clock amount small
    have ru := (coords.reads other label valid rotation amount small).2.1
    let angle := orbitRay sectionMap rotation logq label amount
    change ‖ray (other, sourceDirection rotation label, amount)‖ = 1 at ru
    rw [onRay] at ru
    have angleUnit : ‖angle‖ = 1 := ru
    let beta := sectionBeta sectionMap logq label
    obtain ⟨inside, _, level⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq valid
    have located (axis' : Vec dim) := meridian_location height positive axis' rotation beta label logq
      (FoldedMeridianUndilation.roundSection_unit data rows tube valid) (source_entry buffer inside valid) level
    let placed := location other angle axis
    have unitPlaced : ‖placed‖ = 1 := by
      have ident := Cylinder.join_inner (Real.tanh other • axis) (Real.tanh other • axis) (warp other • angle) (warp other • angle)
      change inner ℝ placed placed = _ at ident
      simp only [real_inner_self_eq_norm_sq, norm_smul, unitAxis, angleUnit, mul_one, Real.norm_eq_abs, sq_abs] at ident
      nlinarith [warp_sq_add_tanh_sq other, norm_nonneg placed]
    let target : Sphere (dim+5) := ⟨placed, mem_sphere_zero_iff_norm.mpr unitPlaced⟩
    have member : target ∈ meridianOrbit dim (physicalAngularGraph (parameter dim) sectionMap height beta label) := by
      rcases le_total 0 other with pos | neg
      · refine ⟨axis, unitAxis, rotation, ?_⟩
        change placed = _
        simpa only [← clock, abs_of_nonneg pos] using located axis
      · refine ⟨-axis, by simpa using unitAxis, rotation, ?_⟩
        change location other angle axis = _
        simpa only [← clock, abs_of_nonpos neg, location, Real.tanh_neg, Real.cosh_neg, neg_smul, smul_neg, neg_neg] using located (-axis)
    have inImage : target ∈ graphRange dim sectionMap height := subset_closure ⟨beta, inside, label, valid, member⟩
    refine ⟨target, solution.image.symm ▸ inImage, ?_⟩
    change placed = location other (ray (other, direction matrix, lift (other, matrix))) axis
    rw [directionEq, eq, onRay]
  have closed : IsClosed (Round.inSpace (range map)) :=
    ((isCompact_range solution.embedding.isEmbedding.continuous).image continuous_subtype_val).isClosed
  have cont : Continuous (fun other : ℝ => placement axis ray ((other, matrix), lift (other, matrix))) := by
    apply continuous_iff_continuousAt.mpr
    intro other
    have line : ContinuousAt (fun val : ℝ => (val, matrix)) other := continuousAt_id.prodMk continuousAt_const
    exact (placement_smooth axis forward (point := (other, matrix)) nonzero _).continuousAt.tendsto.comp
      (line.prodMk ((lift_cont lip nonzero).comp (f := fun val : ℝ => (val, matrix)) line)).tendsto
  exact (closed.preimage cont).closure_subset_iff.mpr (fun other away => regular other away)
    ((dense_compl_singleton (0 : ℝ)) time)

end Cartan.FoldedLiftedGraphSamples
