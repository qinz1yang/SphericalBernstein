import Cartan.Lib.BindingDecayMeridianSamples
import Cartan.Lib.FoldedSharpLevelCoordinates
import Cartan.Lib.CylinderLiftCoordinates

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.BindingLevelPhysicalSamples

open AngularCylinder Folded SharpContinuation FoldedCenterPreparation FoldedSharpLevelCoordinates
  FoldedEndpointRadialWeights FoldedBindingCollar Cylinder BindingDecayMeridianSamples

set_option maxHeartbeats 900000

theorem warp_time {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    warp (stripTime param (Real.exp logq)) = radiusAt param logq := by
  unfold stripTime warp radiusAt
  rw [ite_eq_right positive.ne', Real.cosh_arsinh, ← Real.sqrt_inv]
  congr 1
  rw [div_pow, Real.sq_sqrt positive.le, two_mul, Real.exp_add, ← sq]
  field_simp

theorem strip_positive {param : ℝ} (positive : 0 < param) (logq : ℝ) : 0 < stripTime param (Real.exp logq) := by
  rw [stripTime, ite_eq_right positive.ne', Real.arsinh_pos_iff]
  positivity

theorem physical_weights {param entry logq : ℝ} (positive : 0 < param) (inside : entry ∈ Ioo 0 1)
    (level : entry ^ 2 = FoldedSlice.targetLevel logq) :
    let time := stripTime param (Real.exp logq)
    Real.tanh time = axial param entry ∧ warp time = radius param entry := by
  let time := stripTime param (Real.exp logq)
  let power := Real.exp (2*logq)
  have powPos : 0 < power := Real.exp_pos _
  have denom : 0 < 1+power := by positivity
  have relation : entry^2 * (1+power) = power := (eq_div_iff denom.ne').mp level
  obtain ⟨_,weightPos, axPos, _⟩ := entries positive inside
  have radSq : warp time ^ 2 = param / (param+power) := by rw [show warp time = _ from warp_time positive logq]; exact Real.sq_sqrt (by positivity)
  have axialSq : axial param entry ^ 2 = power/(param+power) := by
    rw [axial, div_pow, FoldedEndpointRadialWeights.weight, Real.sq_sqrt (Real.sqrt_pos.mp weightPos).le, div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mp weightPos)) (by positivity)]
    linear_combination param * relation
  have partition := warp_sq_add_tanh_sq time
  have axisEq : Real.tanh time = axial param entry := by
    apply (sq_eq_sq₀ (tanh_pos_of_time (strip_positive positive logq)).le axPos.1.le).mp
    rw [axialSq]; rw [radSq] at partition
    linarith [show param/(param+power) + power/(param+power) = 1 by field_simp]
  refine ⟨axisEq, ?_⟩
  change warp time = √(1 - axial param entry ^ 2)
  rw [← axisEq, show 1-Real.tanh time^2 = warp time^2 by linarith, Real.sqrt_sq (warp_pos _).le]

private theorem meridian_sample {param : ℝ} (positive : 0 < param) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (beta label logq time : ℝ) (unit : ‖sectionMap beta label‖ = 1) (inside : sectionMap beta label 2 ∈ Ioo 0 1)
    (logEq : logRadius (sectionMap beta label 2) = logq)
    (weightEq : Real.tanh time = axial param (sectionMap beta label 2) ∧ warp time = radius param (sectionMap beta label 2)) :
    let ray := parallelSlice (sectionSlice sectionMap) logq label (height logq label)
    physicalAngularGraph param sectionMap height beta label = !₂[warp time * ray 0,warp time * ray 1,Real.tanh time,warp time * ray 2] := by
  have sample := graph_coordinates (param := param) sectionMap height beta label positive unit inside
  dsimp only at sample ⊢
  rw [logEq] at sample
  simpa only [weightEq.1,weightEq.2] using sample

theorem location_sample {dim : ℕ} (axis : Vec dim) (rotation : FoldedGraphDiagonal.Rotation)
    (time : ℝ) (ray : Vec 3) :
    location time (Round.appendReal (frame.symm (conjugate rotation (frame !₂[ray 0,ray 1,0,0,0]))) (ray 2)) axis =
      act rotation 1 (meridianPoint axis !₂[warp time * ray 0,warp time * ray 1,Real.tanh time,warp time * ray 2]) := by
  apply (coordinates dim).injective
  rw [Polar.coordinates_act, meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  let matrix := conjugate rotation (frame !₂[ray 0,ray 1,0,0,0])
  let vec := Round.appendReal (frame.symm matrix) (ray 2)
  change (coordinates dim) (Round.join (Real.tanh time • axis) (warp time • vec)) = _
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ((split dim 6) (Round.join _ _)).fst = WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec _)
    rw [Polar.split_join_blocks, Matrix.one_mulVec]; rfl
  · apply WithLp.ofLp_injective 2
    have front : ((split 5 1) vec).fst = frame.symm matrix := by ext index; fin_cases index <;> rfl
    have last : lastCoord ((split 5 1) vec).snd = ray 2 := rfl
    apply Prod.ext
    · change frame ((split 5 1) ((split dim 6) (Round.join _ _)).snd).fst = conjugate rotation (frame _)
      rw [Polar.split_join_blocks]
      change frame ((split 5 1) (warp time • vec)).fst = conjugate rotation (frame _)
      rw [map_smul]; change frame (warp time • ((split 5 1) vec).fst) = _
      rw [front,map_smul,LinearIsometryEquiv.apply_symm_apply]
      have scale : (!₂[warp time * ray 0,warp time * ray 1,0,0,0] : Vec 5) = warp time • !₂[ray 0,ray 1,0,0,0] := by
        ext index; fin_cases index <;> simp
      change warp time • matrix = conjugate rotation (frame !₂[warp time * ray 0,warp time * ray 1,0,0,0])
      rw [scale,map_smul]; apply Subtype.ext
      change warp time • (_ * _ * _) = _ * (warp time • _) * _
      rw [mul_smul_comm,smul_mul_assoc]
    · change lastCoord ((split 5 1) ((split dim 6) (Round.join _ _)).snd).snd = _
      rw [Polar.split_join_blocks]
      change lastCoord ((split 5 1) (warp time • vec)).snd = _
      rw [map_smul]; exact congrArg (warp time * ·) last

private theorem location_orbit {dim : ℕ} (axis : Vec dim) (rotation : FoldedGraphDiagonal.Rotation)
    (sectionMap : Field (Vec 4)) (logq label amp time : ℝ) :
    let ray := parallelSlice (sectionSlice sectionMap) logq label amp
    location time (orbitRay sectionMap rotation logq label amp) axis =
      act rotation 1 (meridianPoint axis !₂[warp time * ray 0,warp time * ray 1,Real.tanh time,warp time * ray 2]) :=
  location_sample axis rotation time (parallelSlice (sectionSlice sectionMap) logq label amp)

set_option maxHeartbeats 1800000 in
theorem location_in_image {dim : ℕ} {data : MovingData} {rows : BandRows} {force phase map height}
    (solution : Solution dim (roundSection data rows) force phase map height)
    (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (buffer : SectionBuffer (roundSection data rows)) {graph : LevelGraph 6}
    (pres : Presentation (parameter dim) (roundSection data rows) height graph)
    {axis : Vec dim} (unit : ‖axis‖ = 1) {point : Point 6} (member : point ∈ graph.carrier) (away : point.1 ≠ 0) :
    location |point.1| point.2 axis ∈ Round.inSpace (range map) := by
  let sectionMap := roundSection data rows
  obtain ⟨logq,label,amp,rotation,valid,band,time,rayEq⟩ := pres.covers point member.1 member.2.1 away
  have onRay := pres.on_ray logq label valid amp band rotation point.1 time
  rw [← rayEq,Prod.mk.eta] at onRay
  have ampEq : amp = height logq label := sub_eq_zero.mp (onRay.2.2.2.symm.trans member.2.2)
  let beta := sectionBeta sectionMap logq label
  let entry := sectionMap beta label 2
  obtain ⟨inside,pos,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq valid
  have source : entry ∈ Ioo 0 1 := source_entry buffer inside valid
  have unitSec : ‖sectionMap beta label‖ = 1 := FoldedMeridianUndilation.roundSection_unit data rows tube valid
  have levelEq : entry ^ 2 = FoldedSlice.targetLevel logq := level
  have weights : Real.tanh |point.1| = axial (parameter dim) entry ∧ warp |point.1| = radius (parameter dim) entry := by
    rw [time]; exact physical_weights (logq := logq) positive source levelEq
  have logEq : logRadius entry = logq := recover_logq (logq := logq) (entry := entry) pos levelEq
  have sample := meridian_sample positive sectionMap height beta label logq |point.1| unitSec source logEq weights
  have place : location |point.1| point.2 axis = act rotation 1 (meridianPoint axis (physicalAngularGraph (parameter dim) sectionMap height beta label)) := by
    rw [rayEq,ampEq]
    exact (location_orbit axis rotation sectionMap logq label (height logq label) |point.1|).trans
      (congrArg (fun vec => act rotation 1 (meridianPoint axis vec)) sample.symm)
  let lifted := location |point.1| point.2 axis
  have unitLift : ‖lifted‖ = 1 := by
    have ident := Cylinder.join_inner (Real.tanh |point.1| • axis) (Real.tanh |point.1| • axis) (warp |point.1| • point.2) (warp |point.1| • point.2)
    change inner ℝ lifted lifted = _ at ident
    simp only [real_inner_self_eq_norm_sq, norm_smul, unit, member.2.1, mul_one,Real.norm_eq_abs,sq_abs] at ident
    nlinarith [warp_sq_add_tanh_sq |point.1|, norm_nonneg lifted]
  let target : Sphere (dim+5) := ⟨lifted,mem_sphere_zero_iff_norm.mpr unitLift⟩
  have inOrbit : target ∈ meridianOrbit dim (physicalAngularGraph (parameter dim) sectionMap height beta label) := ⟨axis,unit,rotation,place⟩
  have inGraph : target ∈ graphRange dim sectionMap height := by
    apply subset_closure
    exact ⟨beta,inside,label,valid,inOrbit⟩
  exact ⟨target,solution.image.symm ▸ inGraph,rfl⟩

end Cartan.BindingLevelPhysicalSamples
