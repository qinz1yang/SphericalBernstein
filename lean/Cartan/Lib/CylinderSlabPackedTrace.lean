import Cartan.Lib.CylinderLiftDefining
import Cartan.Lib.CylinderLiftCoordinates
import Cartan.Lib.CylinderLevelGradientCoordinates
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.CylinderProjectedVectors
import Cartan.Lib.AngularContactProjectionTrace

noncomputable section

open Set Filter Topology Function
open scoped InnerProductSpace ContDiff

namespace Cartan.CylinderSlabPackedTrace

open Round Cylinder AngularCylinder

def unpack : Space 7 →L[ℝ] Point 6 := axialCLM.prod horizontalCLM

def pack (point : Point 6) := appendReal point.2 point.1

theorem unpack_pack (point : Point 6) : unpack (pack point) = point :=
  Prod.ext (axial_appendReal point.2 point.1) (horizontal_appendReal point.2 point.1)

theorem unpack_pair (first second : Space 7) : pairing (unpack first) (unpack second) = ⟪first,second⟫_ℝ := by
  rw [inner_horizontal_axial]
  exact add_comm ..

theorem unpack_length (vec : Space 7) : length (unpack vec) = ‖vec‖ := by
  rw [length,unpack_pair,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem raw_pair {field : Point 6 → ℝ} {point : Point 6} (smooth : DifferentiableAt ℝ field point) (vec : Point 6) :
    pairing (grad field point) vec = fderiv ℝ field point vec -
      fderiv ℝ field point (0,point.2) * ⟪point.2,vec.2⟫_ℝ := by
  have ang := smooth.hasFDerivAt.comp point.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) point.1 point.2)
  have eval (dir : Vec 6) : ⟪gradient (fun pos => field (point.1,pos)) point.2,dir⟫_ℝ =
      fderiv ℝ field point (0,dir) := by
    rw [inner_gradient_left]; exact DFunLike.congr_fun ang.fderiv dir
  have split : vec = vec.1 • ((1,0) : Point 6) + (0,vec.2) := by ext <;> simp
  simp only [grad,tangent,pairing,inner_sub_left,real_inner_smul_left,eval]
  rw [show ⟪point.2,gradient (fun pos => field (point.1,pos)) point.2⟫_ℝ = _ from (real_inner_comm ..).trans (eval point.2)]
  conv_rhs => arg 1; rw [split,map_add,map_smul]
  change _ = vec.1 * _ + _ - _
  ring

theorem unpack_gradient {field : Point 6 → ℝ} {point : Space 7} (smooth : DifferentiableAt ℝ field (unpack point)) :
    unpack (productGradient (field ∘ unpack) point) = grad field (unpack point) := by
  have eval := (smooth.hasFDerivAt.comp point unpack.hasFDerivAt).fderiv
  have dual (vec : Space 7) : pairing (unpack (productGradient (field ∘ unpack) point)) (unpack vec) =
      pairing (grad field (unpack point)) (unpack vec) := by
    rw [unpack_pair,real_inner_comm,productGradient_pair,raw_pair smooth,eval]
    simp only [ContinuousLinearMap.comp_apply]
    rw [show unpack (appendReal (horizontal point) 0) = (0,(unpack point).2) from unpack_pack (0,horizontal point)]
    congr 2
    exact real_inner_comm ..
  apply sub_eq_zero.mp
  apply eq_zero_of_dot_self
  rw [dot_sub_left]
  generalize unpack (productGradient (field ∘ unpack) point) - grad field (unpack point) = difference
  simpa only [unpack_pack,sub_eq_zero] using sub_eq_zero.mpr (dual (pack difference))

theorem unpack_radial (point : Space 7) : unpack (appendReal (horizontal point) 0) = (0,horizontal point) :=
  unpack_pack (0,horizontal point)

theorem hessian_test {field : Point 6 → ℝ} {point : Space 7} (smooth : ContDiffAt ℝ ∞ field (unpack point))
    (vec : Space 7) (tang : ⟪horizontal vec,horizontal point⟫_ℝ = 0) :
    hessian field (unpack point) (unpack vec) (unpack vec) =
      fderiv ℝ (fun base => fderiv ℝ (field ∘ unpack) base vec) point vec -
        fderiv ℝ (field ∘ unpack) point (appendReal (horizontal point) 0) * ‖horizontal vec‖ ^ 2 := by
  let equation := field ∘ unpack
  let radial := appendRealL.comp (horizontalCLM.prod (0 : Space 7 →L[ℝ] ℝ))
  have tangentVec : IsCylTangent (unpack point) (unpack vec) := (real_inner_comm ..).trans tang
  have gs := (gradSmoothAt smooth).differentiableAt (by simp)
  let test := (dotLinear (unpack vec)).comp ((fderiv ℝ (grad field) (unpack point)).comp unpack)
  have left : HasFDerivAt (fun base => dotLinear (unpack vec) (grad field (unpack base))) test point :=
    (dotLinear _).hasFDerivAt.comp point (gs.hasFDerivAt.comp point unpack.hasFDerivAt)
  have es : ContDiffAt ℝ ∞ equation point := smooth.comp point unpack.contDiff.contDiffAt
  have derivative := es.fderiv_right (m := ∞) (by simp)
  have da := (derivative.clm_apply (contDiffAt_const (c := vec))).differentiableAt (by simp)
  have db := (derivative.clm_apply radial.contDiff.contDiffAt).differentiableAt (by simp)
  let coeff := (innerSL ℝ (horizontal vec)).comp horizontalCLM
  have right := da.hasFDerivAt.sub (db.hasFDerivAt.mul coeff.hasFDerivAt)
  have agree : (fun base => dotLinear (unpack vec) (grad field (unpack base))) =ᶠ[𝓝 point]
      fun base => fderiv ℝ equation base vec - fderiv ℝ equation base (radial base) * coeff base := by
    have near := (smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by decide)
    filter_upwards [unpack.continuous.continuousAt.tendsto.eventually near] with base hb
    rw [dotLinear_apply,← unpack_gradient (hb.differentiableAt (by decide)),unpack_pair,productGradient_pair]
    rfl
  have eqn := DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq agree)) vec
  change pairing (unpack vec) (fderiv ℝ (grad field) (unpack point) (unpack vec)) =
    fderiv ℝ (fun base => fderiv ℝ equation base vec) point vec -
    (fderiv ℝ equation point (radial point) * coeff vec + coeff point * _) at eqn
  rw [show coeff point = 0 from tang,zero_mul,add_zero,
    show coeff vec = ‖horizontal vec‖ ^ 2 from real_inner_self_eq_norm_sq (horizontal vec)] at eqn
  rw [hessian,tangent_fixed tangentVec,dot_comm]
  exact eqn

def projected (field : Point 6 → ℝ) (point vec : Space 7) :=
  let radial := appendReal (horizontal point) 0
  let gradVec := productGradient (field ∘ unpack) point
  let normal := ‖gradVec‖⁻¹ • gradVec
  vec - ⟪vec,radial⟫_ℝ • radial - ⟪vec,normal⟫_ℝ • normal

theorem unpack_projected {field : Point 6 → ℝ} {point : Space 7} (diff : DifferentiableAt ℝ field (unpack point))
    (unit : ‖horizontal point‖ = 1) (vec : Space 7) :
    unpack (projected field point vec) = levelProjection field (unpack point) (unpack vec) := by
  let gradVec := productGradient (field ∘ unpack) point
  let normal := ‖gradVec‖⁻¹ • gradVec
  let radial := appendReal (horizontal point) 0
  have normEq : unpack normal = unitNormal field (unpack point) := by
    change unpack (‖gradVec‖⁻¹ • gradVec) = (length (grad field (unpack point)))⁻¹ • grad field (unpack point)
    rw [map_smul,← unpack_gradient diff,unpack_length]
  have tangentEq : unpack (vec - ⟪vec,radial⟫_ℝ • radial) = tangent (unpack point) (unpack vec) := by
    rw [map_sub,map_smul,unpack_radial,inner_append_zero,real_inner_comm (horizontal point) (horizontal vec)]
    apply Prod.ext
    · simp [tangent]
    · rfl
  have normalPair : ⟪vec,normal⟫_ℝ = pairing (tangent (unpack point) (unpack vec)) (unitNormal field (unpack point)) := by
    rw [pairing_tangent (normal_mem (point := unpack point) unit field),← normEq,unpack_pair]
  change unpack (_ - ⟪vec,normal⟫_ℝ • normal) = _
  rw [map_sub,map_smul,tangentEq,normalPair,normEq]; rfl

theorem projected_trace {field : Point 6 → ℝ} {point : Space 7} (smooth : ContDiffAt ℝ ∞ field (unpack point))
    (unit : ‖horizontal point‖ = 1) :
    Contact.projectedTrace (unpack point) field (Contact.hessForm field (unpack point)) =
      levelTrace (field ∘ unpack) point := by
  let pos := unpack point
  have eval (vec : Space 7) := unpack_projected (smooth.differentiableAt (by simp)) unit vec
  have each (vec : Space 7) :
      let proj := projected field point vec
      hessian field pos (levelProjection field pos (unpack vec)) (levelProjection field pos (unpack vec)) =
        fderiv ℝ (fun base => fderiv ℝ (field ∘ unpack) base proj) point proj -
          fderiv ℝ (field ∘ unpack) point (appendReal (horizontal point) 0) * ‖horizontal proj‖ ^ 2 := by
    let proj := projected field point vec
    have tang : IsCylTangent pos (unpack proj) := by
      rw [eval]; exact (tangent_mem (point := pos) unit _).sub ((normal_mem (point := pos) unit _).smul _)
    rw [← eval]
    apply hessian_test smooth
    exact (real_inner_comm ..).trans tang
  let entry := fun vec => hessian field pos (levelProjection field pos vec) (levelProjection field pos vec)
  change (∑ index : Option (Fin 6), entry (Contact.frameAxis index)) =
    ∑ index : Fin 7, (let proj := projected field point (axis index); _)
  calc
    _ = ∑ index : Fin 7, entry (unpack (axis index)) := by
      have last : unpack (axis (Fin.last 6)) = Contact.frameAxis (size := 6) none := by
        apply Prod.ext
        · change (axis (Fin.last 6)) (Fin.last 6) = 1; simp [axis]
        · ext idx; change (axis (Fin.last 6)) idx.castSucc = 0
          simp only [axis,PiLp.single_apply,if_neg (Fin.castSucc_ne_last idx)]
      have front (index : Fin 6) : unpack (axis index.castSucc) = Contact.frameAxis (some index) := by
        apply Prod.ext
        · change (axis index.castSucc) (Fin.last 6) = 0
          simp only [axis,PiLp.single_apply,if_neg (Fin.castSucc_ne_last index).symm]
        · ext idx; change (axis index.castSucc) idx.castSucc = (axis index) idx
          simp [axis]
      rw [Fintype.sum_option]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [last,front]; ring
    _ = _ := Finset.sum_congr rfl fun index _ => each (axis index)

theorem parallel_trace {field : Point 6 → ℝ} {point : Space 7} (smooth : ContDiffAt ℝ ∞ field (unpack point))
    (unit : ‖horizontal point‖ = 1) (regular : length (grad field (unpack point)) ≠ 0) (driftField : ℝ → ℝ) :
    parallelTrace driftField field (unpack point) = -levelTrace (field ∘ unpack) point -
      driftField (axial point) * axial (productGradient (field ∘ unpack) point) := by
  rw [Contact.parallel_trace_eq _ _ _ regular,projected_trace smooth unit,← unpack_gradient (smooth.differentiableAt (by simp))]
  rfl

end Cartan.CylinderSlabPackedTrace
