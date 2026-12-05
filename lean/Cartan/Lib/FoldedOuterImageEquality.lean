import Cartan.Lib.FoldedOuterPhysicalCapture
import Cartan.Lib.FoldedOuterRayOrbits

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Cartan.FoldedOuterImageEquality

open AngularCylinder Folded SharpContinuation FoldedCenterPreparation FoldedDoubledRayAtlas FoldedPhysicalRayReadout
  FoldedLiftedGraphSamples FoldedOuterRaySamples FoldedOuterPhysicalCapture FoldedOuterMeridianRoots FoldedOuterRayOrbits
  FoldedSharpLevelCoordinates Cylinder

attribute [local irreducible] roundSection sectionSlice physicalAngularGraph orbitRay meridianPoint

def top (param cut : ℝ) := √param / cut + 1

def radialInput (param time : ℝ) := √param * Real.sinh time

theorem clock_input {param : ℝ} (positive : 0 < param) (time : ℝ) : stripTime param (radialInput param time) = time := by
  rw [stripTime, ite_eq_right positive.ne', radialInput, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr positive).ne', Real.arsinh_sinh]

theorem below_top {param cut time : ℝ} (_positive : 0 < param) (cutPos : 0 < cut) (nonneg : 0 ≤ time)
    (above : cut < warp time) : radialInput param time < top param cut := by
  have hz : 0 ≤ radialInput param time := mul_nonneg (Real.sqrt_nonneg _) (Real.sinh_nonneg_iff.mpr nonneg)
  have prodEq : radialInput param time * warp time = √param * Real.tanh time := by
    rw [radialInput, warp, Real.tanh_eq_sinh_div_cosh]; ring
  have prod := mul_le_mul_of_nonneg_left above.le hz
  rw [prodEq] at prod
  have le := (le_div_iff₀ cutPos).mpr (prod.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.tanh_lt_one _).le))
  exact le.trans_lt (lt_add_one _)

theorem exp_below {param cut : ℝ} (positive : 0 < param) (cutPos : 0 < cut) (logq : ℝ)
    (above : cut < FoldedBindingCollar.radiusAt param logq) : Real.exp logq < top param cut := by
  have eqn := below_top positive cutPos (BindingLevelPhysicalSamples.strip_positive positive logq).le
    ((BindingLevelPhysicalSamples.warp_time positive logq).symm ▸ above)
  simpa [radialInput, stripTime, positive.ne', div_eq_mul_inv, mul_left_comm, (Real.sqrt_pos.mpr positive).ne'] using eqn

theorem rotation_value {param : ℝ} (positive : 0 < param) {height : Field ℝ} {lift : Point 5 → ℝ}
    (values : HeightValues param height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    {rad label : ℝ} (nonneg : 0 ≤ rad) (valid : label ∈ labels) (rotation : FoldedBindingDisk.Rotation) :
    lift (stripTime param rad, sourceDirection rotation label) = lift (site param (rad, label)) := by
  have cont (rot : FoldedBindingDisk.Rotation) : Continuous (fun val => lift (stripTime param val, sourceDirection rot label)) := by
    apply continuous_iff_continuousAt.mpr
    intro val
    have clock : Continuous (fun val => stripTime param val) := by
      simp only [stripTime, ite_eq_right positive.ne']; exact Real.continuous_arsinh.comp (continuous_id.div_const _)
    exact (lift_cont lip (point := (stripTime param val, sourceDirection rot label))
      (FoldedDoubledRaySamples.source_ne_zero rot label)).comp (f := fun val => (stripTime param val, sourceDirection rot label))
      (clock.continuousAt.prodMk continuousAt_const)
  apply ((isClosed_eq (cont rotation) (cont 1)).closure_subset_iff (s := Ioi (0 : ℝ))).mpr _
    (by rw [closure_Ioi]; exact nonneg)
  intro val pos
  change 0 < val at pos
  change lift (stripTime param val, sourceDirection rotation label) = lift (stripTime param val, sourceDirection 1 label)
  have clock := BindingLevelPhysicalSamples.strip_positive positive (Real.log val)
  have read (rot : FoldedBindingDisk.Rotation) := values.regular (Real.log val) label valid rot _ (abs_of_pos clock) 1 zero_lt_one
  simpa only [Real.exp_log pos, one_smul] using (read rotation).trans (read 1).symm

theorem range_closed {dim : ℕ} (sectionMap : Field (Vec 4)) (angle : Field ℝ) :
    IsClosed (Round.inSpace (graphRange dim sectionMap angle)) :=
  (isClosed_closure.isCompact.image continuous_subtype_val).isClosed

theorem range_at {dim : ℕ} {moving : MovingData} {rows : BandRows} {ray : RayMap}
    (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim)) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (coords : Coordinates ray)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (rotation : FoldedBindingDisk.Rotation) {label rad stop : ℝ}
    (valid : label ∈ labels) (nonneg : 0 ≤ rad) (below : rad < stop) (angle : Field ℝ) (root : Plane → ℝ)
    (rootC : ContinuousAt root (rad, label)) (agrees : ∀ radius ∈ Ioo (0 : ℝ) stop,
      angle (Real.log radius) label = root (radius, label) ∧ |root (radius, label)| < 1/2^22) :
    orbitPoint axis rotation (parameter dim) ray rad label (root (rad, label)) ∈
      Round.inSpace (graphRange dim (roundSection moving rows) angle) := by
  let placed := fun radius => orbitPoint axis rotation (parameter dim) ray radius label (root (radius, label))
  have atPos (radius : ℝ) (member : radius ∈ Ioo (0 : ℝ) stop) : placed radius ∈ Round.inSpace (graphRange dim (roundSection moving rows) angle) := by
    obtain ⟨eqn, band⟩ := agrees radius member
    let logq := Real.log radius
    let amp := root (radius, label)
    have hr : Real.exp logq = radius := Real.exp_log member.1
    have scaled := positive_sample positive forward axis rotation logq label amp valid band
    rw [hr] at scaled
    have unitAng := (coords.reads (stripTime (parameter dim) radius) label valid rotation amp band).2.1
    let target : Sphere (dim + 5) := ⟨placed radius, mem_sphere_zero_iff_norm.mpr (location_unit unit unitAng _)⟩
    refine ⟨target, subset_closure ((sample_iff positive tube buffer target).2 ⟨logq, label, valid, rotation, axis, unit, ?_⟩), rfl⟩
    rw [hr, eqn]; exact scaled
  rcases nonneg.eq_or_lt with eqn | pos
  · subst rad
    apply (range_closed _ _).mem_of_tendsto (f := placed) (b := 𝓝[>] (0 : ℝ))
      (((continuous_rad axis rotation positive forward label (rootC.comp (f := fun r : ℝ => (r, label))
        (continuousAt_id.prodMk continuousAt_const))).tendsto).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds below)] with radius pos small using atPos radius ⟨pos, small⟩
  · exact atPos rad ⟨pos, below⟩

theorem coe_mem {dim : ℕ} {surface : Set (Sphere (dim + 5))} (point : Sphere (dim + 5)) :
    point.val ∈ Round.inSpace surface ↔ point ∈ surface :=
  ⟨fun ⟨_, mem, eqn⟩ => (Subtype.ext eqn) ▸ mem, fun mem => ⟨point, mem, rfl⟩⟩

theorem image_eq {dim : ℕ} {moving : MovingData} {rows : BandRows} {ray : RayMap}
    {height angle : Field ℝ} {lift : Point 5 → ℝ} {root : Plane → ℝ} {surface : Set (Sphere (dim+5))}
    (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (coords : Coordinates ray)
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    {fixed : Vec dim} (unitFixed : ‖fixed‖ = 1) (invar : invariant surface) (closed : IsClosed surface)
    {cut width : ℝ} (cutPos : 0 < cut) (bounded : ∀ time label, label ∈ labels → |angle time label| < 1/2^22)
    (agrees : ∀ rad ∈ Ioo (0 : ℝ) (top (parameter dim) cut), ∀ label ∈ labels, angle (Real.log rad) label = root (rad, label))
    (roots : ∀ rad ∈ Ico (0 : ℝ) (top (parameter dim) cut), ∀ label ∈ labels,
      let center := lift (site (parameter dim) (rad, label))
      |root (rad, label) - center| < width ∧ ContinuousAt root (rad, label) ∧
      ∀ amount, |amount - center| ≤ width → |amount| < 1/2^22 →
      (sample fixed (parameter dim) ray ((rad, label), amount) ∈ Round.inSpace surface ↔ amount = root (rad, label)))
    (captures : ∀ point ∈ surface, cut < radius point → projection dim point.val ∈ coords.tube ∧
      |readout dim coords lift point.val| < width) (point : Sphere (dim+5)) (above : cut < radius point) :
    point ∈ graphRange dim (roundSection moving rows) angle ↔ point ∈ surface := by
  let param := parameter dim
  constructor
  · intro onGraph
    apply closed.mem_of_frequently_of_tendsto (f := id) _ tendsto_id
    have often := (mem_closure_iff_frequently.mp onGraph).and_eventually (radius_cont.continuousAt.eventually_const_lt above)
    refine often.mono ?_
    rintro target ⟨member, large⟩
    obtain ⟨logq, label, valid, rotation, axis, unit, placed⟩ := (sample_iff positive tube buffer _).1 member
    let rad := Real.exp logq
    let amount := angle logq label
    have band := bounded logq label valid
    have pos := BindingLevelPhysicalSamples.strip_positive positive logq
    have rayEq := forward.regular logq label valid rotation _ (abs_of_pos pos) amount band
    have unitAng := (congrArg norm rayEq).symm.trans (coords.reads _ label valid rotation amount band).2.1
    have aboveQ : cut < FoldedBindingCollar.radiusAt param logq := by
      rwa [radius, placed, location_radius axis unitAng, BindingLevelPhysicalSamples.warp_time positive logq] at large
    have below := exp_below positive cutPos logq aboveQ
    have eqn : amount = root (rad, label) := by simpa only [rad, Real.log_exp] using agrees rad ⟨Real.exp_pos _, below⟩ label valid
    obtain ⟨near, _, only⟩ := roots rad ⟨(Real.exp_pos _).le, below⟩ label valid
    apply (coe_mem target).mp
    rw [placed, ← positive_sample positive forward axis rotation logq label amount valid band,
      orbit_mem_iff positive tube cap buffer forward invar (unitFixed.trans unit.symm) rotation _ _ _ valid band]
    exact (only amount (eqn.symm ▸ near.le) band).2 eqn
  · intro member
    obtain ⟨inTube, error⟩ := captures point member above
    let proj := projection dim point.val
    let station := proj.1
    let rad := radialInput param station
    obtain ⟨nonneg, unitAng, radiusEq, axis, unitAxis, placed⟩ := representation fixed unitFixed point (cutPos.trans above)
    have radPos : 0 ≤ rad := mul_nonneg (Real.sqrt_nonneg _) (Real.sinh_nonneg_iff.mpr nonneg)
    have below := below_top positive cutPos nonneg (radiusEq.symm ▸ above)
    have clockEq : stripTime param rad = station := clock_input positive _
    obtain ⟨label, valid, rotation, amount, band, rayEq⟩ := coords.covers proj inTube unitAng
    have projEq : (station, ray (station, sourceDirection rotation label, amount)) = proj := Prod.ext rfl rayEq.symm
    obtain ⟨_, _, rise, foot⟩ := coords.reads station label valid rotation amount band
    rw [projEq] at rise foot
    have centerEq := rotation_value positive values lip radPos valid rotation
    rw [clockEq] at centerEq
    change |coords.distance proj - lift (coords.foot proj)| < width at error
    rw [rise, foot, centerEq] at error
    have placedEq : orbitPoint axis rotation param ray rad label amount = point.val := by
      change location (stripTime param rad) (ray (stripTime param rad, _, amount)) axis = _
      rw [clockEq, ← rayEq]; exact placed
    have orbitHit : orbitPoint axis rotation param ray rad label amount ∈ Round.inSpace surface := placedEq ▸ (coe_mem point).2 member
    have trans := orbit_mem_iff positive tube cap buffer forward invar (unitFixed.trans unitAxis.symm) rotation rad label amount valid band
    obtain ⟨_, cont, only⟩ := roots rad ⟨radPos, below⟩ label valid
    have rootEq := (only amount error.le band).1 (trans.mp orbitHit)
    apply (coe_mem point).mp
    rw [← placedEq, rootEq]
    exact range_at positive tube buffer forward coords unitAxis rotation valid radPos below angle root cont (by
      intro value hv
      have agree := agrees value hv label valid
      exact ⟨agree, agree ▸ bounded _ label valid⟩)

end Cartan.FoldedOuterImageEquality
