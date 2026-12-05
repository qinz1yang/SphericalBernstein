import Cartan.Spec.cartan_moving_angular_area_hessian
import Cartan.Lib.AngularDisplacedDensity
import Cartan.Lib.MovingAngularKinematics
import Cartan.Lib.MovingAngularAreaIntegral

noncomputable section

open Set Filter Topology Matrix Cartan.Round Cartan.Angular Cartan.Variation
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Proof

private theorem pointwise_hessian {dim : ℕ} {domain : Set (Parameter dim)} {pos nor : Family dim}
    {height : Parameter dim → ℝ} (ho : IsOpen domain) (hr : RegularFamily domain pos nor)
    (hh : ContDiff ℝ ∞ height) {point : Parameter dim} (hp : point ∈ domain) :
    HasDerivAt (deriv (fun t => productArea (fun x => displaced pos nor height (t,x)) point))
      (coefficient pos nor height point) 0 := by
  have ids := regularFamily_frameIdentities ho hr hp
  let tangent := sliceFrame pos point
  let inverse := (gram ℝ tangent)⁻¹
  let shapeM := sliceShape pos nor point
  let mat := fun t => parallelMatrix shapeM (t * height point)
  let jac := fun t => (mat t).det
  let du := first (slice height point.1) point.2
  let db := first (slice (normalRate pos nor) point.1) point.2
  let cov := fun t => du ᵥ* (mat t)⁻¹
  let angular := fun t => cov t ⬝ᵥ (inverse *ᵥ cov t)
  let mixed := fun t => cov t ⬝ᵥ (inverse *ᵥ db)
  let speed := normalRate pos nor point
  let transported := velocity height point - du ⬝ᵥ sliceShift pos point
  let base := Real.sqrt (gram ℝ tangent).det
  have hj : Jet jac 1 (-shapeM.trace * height point) (((-shapeM.trace)^2 - (shapeM*shapeM).trace - dim) * height point^2) :=
    parallelMatrix_det_jet shapeM (height point)
  have hentry (i j) : ContDiffAt ℝ 2 (fun t => mat t i j) 0 :=
    ((contDiffAt_parallelMatrix shapeM _ i j).comp 0 (contDiffAt_id.mul contDiffAt_const)).of_le (by decide)
  have hzero : mat 0 = 1 := by simp [mat, parallelMatrix_zero]
  have hinv (i j) := contDiffAt_coordinateInv hentry (by simp [hzero]) i j
  have hcov (i : Fin dim) : ContDiffAt ℝ 2 (fun t => cov t i) 0 :=
    ContDiffAt.sum (s := Finset.univ) fun j _ => contDiffAt_const.mul (hinv j i)
  have hang : ContDiffAt ℝ 2 angular 0 := ContDiffAt.sum (s := Finset.univ) fun i _ =>
    (hcov i).mul (ContDiffAt.sum (s := Finset.univ) fun j _ => contDiffAt_const.mul (hcov j))
  have hmix : ContDiffAt ℝ 2 mixed 0 := ContDiffAt.sum (s := Finset.univ) fun i _ => (hcov i).mul contDiffAt_const
  have hd := movingAngularScalarHessian base speed (height point) transported (-shapeM.trace)
    (shapeM*shapeM).trace dim hj hang hmix
  have hpos : 0 < jac 0 := by rw [hj.val_eq]; norm_num
  have hsame : (fun t => productArea (fun x => displaced pos nor height (t,x)) point) =ᶠ[𝓝 0]
      (fun t => base * jac t * Real.sqrt (1 + t^2 * angular t +
        (speed + t*transported + t*Real.sin (t*height point)*mixed t)^2)) := by
    filter_upwards [hj.smooth.continuousAt.tendsto.eventually_const_lt hpos] with t ht
    exact displaced_productArea ids ((hr.1.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
      ((hr.2.1.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)) (hh.differentiable (by simp) point) t ht
  apply (hd.congr_of_eventuallyEq hsame.deriv).congr_deriv
  have hcov0 : cov 0 = du := by simp [cov,hzero]
  have expand (v w : Fin dim → ℝ) : v ⬝ᵥ (inverse *ᵥ w) = ∑ i, ∑ j, v i * inverse i j * w j := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have symm : (gram ℝ tangent).IsSymm := by ext i j; exact real_inner_comm (tangent i) (tangent j)
  have ha0 : angular 0 = ∑ i, ∑ j, du i * inverse i j * du j := by
    dsimp only [angular]; rw [hcov0, expand]
  have hm0 : mixed 0 = ∑ i, ∑ j, db i * inverse i j * du j := by
    dsimp only [mixed]; rw [hcov0, symm.inv.dotProduct_mulVec_comm (x := du) (y := db), expand]
  rw [ha0, hm0]
  unfold coefficient
  rw [base_productArea ids]
  rfl

theorem cartan_moving_angular_area_hessian : Cartan.Spec.cartan_moving_angular_area_hessian := by
  intro dim _ domain pos nor weight height ho hr hw hh hk hsub
  apply areaChange_hessian_of_pointwise ho hr hw hh hk hsub
  exact fun point hp => pointwise_hessian ho hr hh (hsub hp)

end Cartan.Proof
