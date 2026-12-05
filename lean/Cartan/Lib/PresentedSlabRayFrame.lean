import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.CoreSlabMeridianRates
import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.PresentedSlabRayFrame

open AngularCylinder FoldedCoreSlab CoreSlabOrbitCoordinates FoldedContactGram
open CoreSlabMeridianRates FoldedChamberHessianFiber

abbrev place (rotation : FoldedBindingDisk.Rotation) := lift rotation false

abbrev site (points : Field (Vec 3)) (param time label angle : ℝ) (rotation : FoldedBindingDisk.Rotation) :
    Point 6 := (timeAt param time, place rotation (parallelSlice points time label angle))

abbrev unitRay (points : Field (Vec 3)) (time label angle : ℝ) (rotation : FoldedBindingDisk.Rotation) :=
  place rotation (FoldedContactGram.ray points time label angle)

abbrev along (points : Field (Vec 3)) (time label : ℝ) (rotation : FoldedBindingDisk.Rotation) :=
  place rotation (FoldedContactGram.tangent points time label)

theorem regular_frame {points : Field (Vec 3)} (regular : Regular points) (param time : ℝ) {label : ℝ}
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) : Frame points param time label := by
  have near : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 (time,label) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,valid⟩
  exact FoldedContactRegularFrame.of_regular param ((regular.1 _ ⟨mem_univ _,valid⟩).contDiffAt near)
    (eventually_of_mem near fun pos hz => (regular.2 pos.1 pos.2 hz.2).1)
    (norm_pos_iff.mp (regular.2 time label valid).2.1)

theorem placed_frame {points : Field (Vec 3)} {param time label : ℝ}
    (frame : Frame points param time label) (angle : ℝ) (rotation : FoldedBindingDisk.Rotation) :
    let pos := site points param time label angle rotation
    let normal := unitRay points time label angle rotation
    let tangent := along points time label rotation
    ⟪normal,normal⟫_ℝ = 1 ∧ ⟪pos.2,normal⟫_ℝ = 0 ∧ ⟪tangent,pos.2⟫_ℝ = 0 ∧
      ⟪tangent,normal⟫_ℝ = 0 ∧ ⟪tangent,tangent⟫_ℝ = 1 := by
  dsimp only [site,unitRay,along,place]
  have np := (real_inner_comm ..).trans frame.pointNormal
  have tp := (real_inner_comm ..).trans frame.pointTangent
  have tn := (real_inner_comm ..).trans frame.normalTangent
  simp only [lift_inner]
  simp only [parallelSlice, FoldedContactGram.ray, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, np, tp, tn, frame.pointNormal]
  simp only [real_inner_self_eq_norm_sq, frame.normalUnit, frame.pointUnit, frame.tangentUnit,
    one_pow, mul_one, mul_zero, add_zero, zero_add, and_true]
  constructor <;> nlinarith only [Real.sin_sq_add_cos_sq angle]

variable {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
  {param time label angle : ℝ}

theorem ray_values (model : Presents param sectionMap height graph)
    (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6))
    (small : |angle| < 1/2^22) (rotation : FoldedBindingDisk.Rotation) :
    let pos := site (Folded.sectionSlice sectionMap) param time label angle rotation
    pos ∈ graph.tube ∧ ‖pos.2‖ = 1 ∧ graph.distance pos = angle := by
  have full : label ∈ SharpContinuation.labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2.le⟩
  obtain ⟨member,unit,dist,_⟩ := model.rays time radial label full angle small rotation
  exact ⟨member,unit,dist⟩

set_option maxHeartbeats 1500000 in
theorem distance_gradient (model : Presents param sectionMap height graph) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6)) (small : |angle| < 1/2^22) (rotation : FoldedBindingDisk.Rotation) :
    let points := Folded.sectionSlice sectionMap
    grad graph.distance (site points param time label angle rotation) =
      (-(measureSlice points param time label).speed,unitRay points time label angle rotation) := by
  let points := Folded.sectionSlice sectionMap
  let pos := site points param time label angle rotation
  let normal := unitRay points time label angle rotation
  let tangent := along points time label rotation
  let rate := timeRate param time
  let sl := measureSlice points param time label
  let slide := slideAt points param time label angle
  let liftMap := place rotation
  have frame := regular_frame regular param time valid
  obtain ⟨nn,pn,pt,tn,_⟩ := placed_frame frame angle rotation
  have facts := ray_values model radial valid small rotation
  have gd : DifferentiableAt ℝ graph.distance pos :=
    (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds facts.1)).differentiableAt (by simp)
  have near : ∀ᶠ arg in 𝓝 angle, |arg| < 1/2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have rayJet : HasDerivAt (fun arg => site points param time label arg rotation) (0,normal) angle :=
    (hasDerivAt_const _ _).prodMk (liftMap.hasFDerivAt.comp_hasDerivAt angle
      (((Real.hasDerivAt_cos angle).smul_const _).add ((Real.hasDerivAt_sin angle).smul_const _)))
  have inverse : (fun arg => graph.distance (site points param time label arg rotation)) =ᶠ[𝓝 angle] id :=
    near.mono fun arg ha => (ray_values model radial valid ha rotation).2.2
  have test := (gd.hasFDerivAt.comp_hasDerivAt angle rayJet).unique ((hasDerivAt_id angle).congr_of_eventuallyEq inverse)
  change fderiv ℝ graph.distance pos (0,normal) = 1 at test
  rw [← pairing_grad_apply gd _ pn] at test
  have gn : (grad graph.distance pos).2 = normal := by
    have gp := graph.angular_unit pos facts.1 facts.2.1
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have ip : ⟪(grad graph.distance pos).2,normal⟫_ℝ = 1 := by simpa only [pairing,mul_zero,zero_add] using test
    simp only [inner_sub_left,inner_sub_right,ip,(real_inner_comm ..).trans ip,
      show ⟪normal,normal⟫_ℝ = 1 from nn,real_inner_self_eq_norm_sq,gp,one_pow,sub_self]
  have jet : HasDerivAt (fun arg => site points param arg label angle rotation)
      (rate⁻¹,rate⁻¹ • (sl.speed • normal + slide • tangent)) time := by
    have hd := liftMap.hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive angle)
    change HasDerivAt _ (liftMap (rate⁻¹ • (sl.speed • FoldedContactGram.ray points time label angle +
      slide • FoldedContactGram.tangent points time label))) time at hd
    rw [map_smul,map_add,map_smul,map_smul] at hd
    exact (time_derivative positive time).prodMk hd
  have nearT := Real.continuous_exp.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds radial)
  have fixed : (fun arg => graph.distance (site points param arg label angle rotation)) =ᶠ[𝓝 time] fun _ => angle :=
    nearT.mono fun arg ht => (ray_values model ht valid small rotation).2.2
  have timeTest := (gd.hasFDerivAt.comp_hasDerivAt time jet).unique ((hasDerivAt_const time angle).congr_of_eventuallyEq fixed)
  let velocity : Point 6 := (rate⁻¹,rate⁻¹ • (sl.speed • normal + slide • tangent))
  have orth : ⟪pos.2,velocity.2⟫_ℝ = 0 := by
    simp only [velocity,real_inner_smul_right,inner_add_right,show ⟪pos.2,normal⟫_ℝ = 0 from pn,
      show ⟪pos.2,tangent⟫_ℝ = 0 from (real_inner_comm ..).trans pt,mul_zero,add_zero]
  change fderiv ℝ graph.distance pos velocity = 0 at timeTest
  rw [← pairing_grad_apply gd velocity orth] at timeTest
  simp only [pairing,velocity,gn,inner_add_right,real_inner_smul_right,
    show ⟪normal,normal⟫_ℝ = 1 from nn,show ⟪normal,tangent⟫_ℝ = 0 from (real_inner_comm ..).trans tn,
    mul_one,mul_zero,add_zero] at timeTest
  have rp : 0 < rate := by dsimp [rate,timeRate]; positivity
  apply Prod.ext _ gn
  change (grad graph.distance pos).1 = -sl.speed
  field_simp [rp.ne'] at timeTest
  linarith only [timeTest]

end Cartan.PresentedSlabRayFrame
