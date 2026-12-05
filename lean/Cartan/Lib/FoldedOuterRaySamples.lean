import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.FoldedLiftedGraphSamples
import Cartan.Lib.FoldedPhysicalRayReadout
import Cartan.Lib.CylinderLocationCoordinates

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Cartan.FoldedOuterRaySamples

open AngularCylinder Folded SharpContinuation FoldedDoubledRayAtlas FoldedCenterPreparation
  FoldedEndpointRadialWeights FoldedLiftedGraphSamples FoldedSharpLevelCoordinates Cylinder
  FoldedPhysicalRayReadout

attribute [local irreducible] roundSection physicalAngularGraph sectionBeta orbitRay meridianPoint

variable {dim : ℕ} {moving : MovingData} {rows : BandRows}
  {height : Field ℝ} {ray : RayMap}

theorem sample_iff (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows)) (point : Sphere (dim + 5)) :
    point ∈ FoldedEndpointOrbitClosure.samples dim
        (physicalAngularGraph (parameter dim) (roundSection moving rows) height) ↔
      ∃ logq label, label ∈ labels ∧ ∃ rotation, ∃ axis : Vec dim, ‖axis‖ = 1 ∧
        point.val = location (stripTime (parameter dim) (Real.exp logq))
          (orbitRay (roundSection moving rows) rotation logq label (height logq label)) axis := by
  constructor
  · rintro ⟨beta, inside, label, valid, axis, unit, rotation, placed⟩
    let entry := roundSection moving rows beta label 2
    let logq := logRadius entry
    have inEntry : entry ∈ Ioo 0 1 := source_entry buffer inside valid
    have level : entry ^ 2 = FoldedSlice.targetLevel logq :=
      (congrArg (fun value : ℝ => value ^ 2) (FoldedTestPackedPath.axis_log inEntry).symm).trans
        (FoldedPhysicalParallelCoordinates.timeAxis_sq logq)
    exact ⟨logq, label, valid, rotation, axis, unit, placed.trans
      (meridian_location height positive axis rotation beta label logq
        (FoldedMeridianUndilation.roundSection_unit moving rows tube valid) inEntry level).symm⟩
  · rintro ⟨logq, label, valid, rotation, axis, unit, placed⟩
    let beta := sectionBeta (roundSection moving rows) logq label
    obtain ⟨inside, _, level⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq valid
    exact ⟨beta, inside, label, valid, axis, unit, rotation, placed.trans
      (meridian_location height positive axis rotation beta label logq
        (FoldedMeridianUndilation.roundSection_unit moving rows tube valid)
        (source_entry buffer inside valid) level)⟩

theorem location_unit {axis : Vec dim} (unitAxis : ‖axis‖ = 1) {angular : Vec 6}
    (unitAngular : ‖angular‖ = 1) (time : ℝ) : ‖location time angular axis‖ = 1 := by
  have ident := Cylinder.join_inner (Real.tanh time • axis) (Real.tanh time • axis)
    (warp time • angular) (warp time • angular)
  change inner ℝ (location time angular axis) (location time angular axis) = _ at ident
  simp only [real_inner_self_eq_norm_sq, norm_smul, unitAxis, unitAngular, mul_one, Real.norm_eq_abs,
    sq_abs] at ident
  nlinarith [warp_sq_add_tanh_sq time, norm_nonneg (location time angular axis)]

theorem location_radius (axis : Vec dim) {angular : Vec 6} (unitAngular : ‖angular‖ = 1) (time : ℝ) :
    ‖Round.nonaxial dim (location time angular axis)‖ = warp time := by
  change ‖Round.nonaxial dim (Round.join _ _)‖ = _
  rw [Cylinder.nonaxial_join', norm_smul, Real.norm_eq_abs, abs_of_pos (warp_pos _), unitAngular, mul_one]

theorem placement_in_base (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (coords : Coordinates ray)
    {base : Set (Sphere (dim + 5))} (present : FoldedShortAngularCover.Presentation dim
      (roundSection moving rows) base height) {lift : Point 5 → ℝ}
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (time : ℝ) {matrix : Vec 5} (nonzero : matrix ≠ 0) :
    placement axis ray ((time, matrix), lift (time, matrix)) ∈ Round.inSpace base := by
  have dirUnit : ‖direction matrix‖ = 1 := NormedSpace.norm_normalize nonzero
  obtain ⟨label, valid, rotation, repr⟩ := FoldedSlabChartRayLaws.direction_presentation dirUnit
  change direction matrix = sourceDirection rotation label at repr
  have closed : IsClosed (Round.inSpace base) := by
    rw [← present.image]
    exact (isClosed_closure.isCompact.image continuous_subtype_val).isClosed
  have cont : Continuous (fun clock : ℝ => placement axis ray ((clock, matrix), lift (clock, matrix))) := by
    apply continuous_iff_continuousAt.mpr
    intro clock
    have line : ContinuousAt (fun val : ℝ => (val, matrix)) clock := continuousAt_id.prodMk continuousAt_const
    exact (placement_smooth axis forward (point := (clock, matrix)) nonzero _).continuousAt.tendsto.comp
      (line.prodMk ((lift_cont lip nonzero).comp (f := fun val : ℝ => (val, matrix)) line)).tendsto
  apply (closed.preimage cont).closure_subset_iff.mpr _ ((dense_compl_singleton (0 : ℝ)) time)
  intro clock away
  obtain ⟨logq, clockEq⟩ := signed_clock positive away
  let amount := height logq label
  have small : |amount| < 1 / 2 ^ 22 := (present.jet.1 logq label valid).trans_lt (by norm_num)
  have liftEq := values.regular logq label valid rotation clock clockEq ‖matrix‖ (norm_pos_iff.mpr nonzero)
  rw [← repr, direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr nonzero), one_smul] at liftEq
  let angular := orbitRay (roundSection moving rows) rotation logq label amount
  have rayEq := forward.regular logq label valid rotation clock clockEq amount small
  have unitAng : ‖angular‖ = 1 := (congrArg norm rayEq).symm.trans
    (coords.reads clock label valid rotation amount small).2.1
  let target : Sphere (dim + 5) := ⟨location clock angular axis,
    mem_sphere_zero_iff_norm.mpr (location_unit unit unitAng clock)⟩
  have member : target ∈ FoldedEndpointOrbitClosure.samples dim
      (physicalAngularGraph (parameter dim) (roundSection moving rows) height) := by
    apply (sample_iff (height := height) positive tube buffer target).2
    refine ⟨logq, label, valid, rotation, ?_⟩
    rw [← clockEq]
    rcases le_total 0 clock with pos | neg
    · exact ⟨axis, unit, by rw [abs_of_nonneg pos]⟩
    · exact ⟨-axis, by simpa using unit, by
        change location clock angular axis = location |clock| angular (-axis)
        simp [abs_of_nonpos neg, location]⟩
  refine ⟨target, present.image ▸ subset_closure member, ?_⟩
  change location clock angular axis = location clock (ray (clock, direction matrix, lift (clock, matrix))) axis
  rw [repr, liftEq, rayEq]

theorem readout_zero (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (coords : Coordinates ray)
    {base : Set (Sphere (dim + 5))} (present : FoldedShortAngularCover.Presentation dim
      (roundSection moving rows) base height) {lift : Point 5 → ℝ}
    (values : HeightValues (parameter dim) height lift) {point : Vec (dim + 6)}
    (member : point ∈ Round.inSpace base) (cont : ContinuousAt (readout dim coords lift) point) :
    readout dim coords lift point = 0 := by
  obtain ⟨target, inBase, rfl⟩ := member
  rw [← present.image] at inBase
  change target ∈ closure (FoldedEndpointOrbitClosure.samples dim _) at inBase
  apply isClosed_singleton.mem_of_frequently_of_tendsto (s := ({0} : Set ℝ)) _
    (cont.tendsto.comp continuous_subtype_val.continuousAt.tendsto)
  refine (mem_closure_iff_frequently.mp inBase).mono ?_
  intro sample inside
  obtain ⟨logq, label, valid, rotation, axis, unit, placed⟩ := (sample_iff positive tube buffer sample).1 inside
  let clock := stripTime (parameter dim) (Real.exp logq)
  have pos : 0 < clock := BindingLevelPhysicalSamples.strip_positive positive logq
  have small := (present.jet.1 logq label valid).trans_lt (by norm_num : (1 : ℝ) / 2^23 < 1 / 2^22)
  have rayEq := forward.regular logq label valid rotation clock (abs_of_pos pos) _ small
  obtain ⟨_, _, dist, foot⟩ := coords.reads clock label valid rotation _ small
  have liftEq := values.regular logq label valid rotation clock (abs_of_pos pos) 1 zero_lt_one
  rw [one_smul] at liftEq
  change readout dim coords lift sample.val = 0
  rw [placed, ← rayEq, readout, projection_location unit, abs_of_pos pos, dist, foot, liftEq, sub_self]

end Cartan.FoldedOuterRaySamples
