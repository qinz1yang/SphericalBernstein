import Cartan.Spec.angular_cylinder_unit_tensor_bounds_of_closure
import Cartan.Lib.AngularCylinderContactHessian

open scoped ContDiff Topology
open Cartan.AngularCylinder Cartan.AngularCylinder.Contact

namespace Cartan.Proof

variable {size : ℕ} {point : Point size} {field : Point size → ℝ}

private theorem smoothTangentMapAt (point : Point size) :
    ContDiffAt ℝ ∞ (Contact.tangentMap (size := size)) point := by
  unfold Contact.tangentMap
  fun_prop

private theorem smoothHessianMapAt (smooth : ContDiffAt ℝ ∞ field point) :
    ContDiffAt ℝ ∞ (hessianMap field) point := by
  have projected := smoothTangentMapAt point
  have derivative := (gradSmoothAt smooth).fderiv_right (m := ∞) (by simp)
  unfold hessianMap
  apply ContDiffAt.clm_comp
  · let post : (Point size →L[ℝ] Point size) →L[ℝ] (Point size →L[ℝ] Point size →L[ℝ] ℝ) :=
      ((cylPairMap.precompR (Point size)).flip)
    have smoothPost := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
      (E := Point size →L[ℝ] Point size) (F := Point size →L[ℝ] Point size →L[ℝ] ℝ) post
    exact smoothPost.contDiffAt.comp point projected
  · exact derivative.clm_comp projected

private theorem thirdAtUnit (smooth : ContDiffAt ℝ ∞ field point) (unit : ‖point.2‖ = 1)
    (first second last : Point size) :
    third field point first second last =
      fderiv ℝ (hessianMap field) point (tangent point first) second last := by
  have projected := tangent_mem (point := point)
    (by rw [real_inner_self_eq_norm_sq, unit, one_pow]) first
  simpa only [third, tangent_fixed projected] using third_eq_form smooth projected second last

theorem angular_cylinder_unit_tensor_bounds_of_closure :
    Cartan.Spec.angular_cylinder_unit_tensor_bounds_of_closure := by
  intro size graph samples speed curvature thirdSize tests point inTube unit inClosure
  have smoothAt (pos : Point size) (inside : pos ∈ graph.tube) :=
    graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds inside)
  have smooth := smoothAt point inTube
  have form := smoothHessianMapAt smooth
  have lengthCont : Continuous (length (size := size)) := by
    unfold length pairing
    fun_prop
  have projectCont (vec : Point size) : ContinuousAt (fun pos => tangent pos vec) point := by
    simpa only [tangentMap_apply] using
      (smoothTangentMapAt point).continuousAt.clm_apply (continuousAt_const (y := vec))
  have pass {lhs rhs : Point size → ℝ} (left : ContinuousAt lhs point)
      (right : ContinuousAt rhs point) (bound : ∀ pos ∈ samples, lhs pos ≤ rhs pos) :
      lhs point ≤ rhs point :=
    le_of_tendsto_of_tendsto_of_frequently left right ((mem_closure_iff_frequently.mp inClosure).mono bound)
  refine ⟨?_, ?_, ?_⟩
  · exact pass (lhs := fun pos => length (grad graph.distance pos)) (rhs := fun _ => speed)
      (lengthCont.continuousAt.comp (gradSmoothAt smooth).continuousAt) continuousAt_const
      (fun pos member => (tests pos member).2.2.1)
  · intro left right
    refine pass (lhs := fun pos => |hessian graph.distance pos left right|)
      (rhs := fun _ => curvature * length left * length right) ?_ continuousAt_const
      (fun pos member => (tests pos member).2.2.2.1 left right)
    simpa only [hessianMap_apply] using
      ((form.continuousAt.clm_apply (continuousAt_const (y := left))).clm_apply
        (continuousAt_const (y := right))).abs
  · intro first second last secondTan lastTan
    let lhs := fun pos : Point size => |fderiv ℝ (hessianMap graph.distance) pos
      (tangent pos first) (tangent pos second) (tangent pos last)|
    let rhs := fun pos : Point size => thirdSize * length first *
      length (tangent pos second) * length (tangent pos last)
    have left : ContinuousAt lhs point :=
      ((((form.continuousAt_fderiv (by simp)).clm_apply (projectCont first)).clm_apply
        (projectCont second)).clm_apply (projectCont last)).abs
    have right : ContinuousAt rhs point :=
      (continuousAt_const.mul (lengthCont.continuousAt.comp (projectCont second))).mul
        (lengthCont.continuousAt.comp (projectCont last))
    have bound : lhs point ≤ rhs point := by
      apply pass left right
      intro pos member
      obtain ⟨inside, posUnit, _, _, sampleThird⟩ := tests pos member
      have radial : inner ℝ pos.2 pos.2 = 1 := by rw [real_inner_self_eq_norm_sq, posUnit, one_pow]
      simpa only [lhs, rhs, ← thirdAtUnit (smoothAt pos inside) posUnit] using
        sampleThird first (tangent pos second) (tangent pos last)
          (tangent_mem radial second) (tangent_mem radial last)
    simpa only [lhs, rhs, tangent_fixed secondTan, tangent_fixed lastTan,
      ← thirdAtUnit smooth unit] using bound

end Cartan.Proof
