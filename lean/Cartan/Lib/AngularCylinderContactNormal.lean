import Cartan.Lib.AngularCylinderContactGeometry

noncomputable section

open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ} {point direction : Point size} {field : Point size → ℝ}

theorem pair_diff {left right : Point size → Point size} (hl : DifferentiableAt ℝ left point)
    (hr : DifferentiableAt ℝ right point) : DifferentiableAt ℝ (fun y => pairing (left y) (right y)) point :=
  (pairingForm.toContinuousBilinearMap.hasFDerivAt_of_bilinear hl.hasFDerivAt hr.hasFDerivAt).differentiableAt

theorem pair_deriv {left right : Point size → Point size} (hl : DifferentiableAt ℝ left point)
    (hr : DifferentiableAt ℝ right point) (dir : Point size) :
    fderiv ℝ (fun y => pairing (left y) (right y)) point dir =
      pairing (left point) (fderiv ℝ right point dir) + pairing (fderiv ℝ left point dir) (right point) :=
  DFunLike.congr_fun (pairingForm.toContinuousBilinearMap.fderiv_of_bilinear hl hr) dir

theorem length_grad_diff (hg : DifferentiableAt ℝ (grad field) point) (hq : length (grad field point) ≠ 0) :
    DifferentiableAt ℝ (fun y => length (grad field y)) point := by
  exact (pair_diff hg hg).sqrt (by rw [← length_sq]; exact pow_ne_zero _ hq)

theorem normal_diff (hg : DifferentiableAt ℝ (grad field) point) (hq : length (grad field point) ≠ 0) :
    DifferentiableAt ℝ (unitNormal field) point := ((length_grad_diff hg hq).inv hq).smul hg

theorem normal_deriv_orthogonal (hg : DifferentiableAt ℝ (grad field) point) (hq : length (grad field point) ≠ 0)
    (direction : Point size) : pairing (unitNormal field point) (fderiv ℝ (unitNormal field) point direction) = 0 := by
  have heq : (fun y => pairing (unitNormal field y) (unitNormal field y)) =ᶠ[𝓝 point] fun _ => (1 : ℝ) := by
    filter_upwards [(length_grad_diff hg hq).continuousAt.eventually_ne hq] with y hy
    exact normalized_self hy
  have hz := DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) direction
  rw [pair_deriv (normal_diff hg hq) (normal_diff hg hq),
    cylPair_comm (fderiv ℝ (unitNormal field) point direction) (unitNormal field point)] at hz
  simp only [fderiv_const_apply, zero_apply] at hz
  linarith

theorem normal_variation_orthogonal (hx : inner ℝ point.2 point.2 = 1)
    (hg : DifferentiableAt ℝ (grad field) point) (hq : length (grad field point) ≠ 0) (dir : Point size) :
    pairing (unitNormal field point) (normalVariation field point dir) = 0 := by
  rw [normalVariation, pair_tangent_right (normal_mem hx _)]
  exact normal_deriv_orthogonal hg hq _

theorem parallel_variation_le {curvature : ℝ} (hx : inner ℝ point.2 point.2 = 1)
    (hd : IsTangent point direction) (hg : DifferentiableAt ℝ (grad field) point)
    (hq : 1 ≤ length (grad field point)) (hK : 0 ≤ curvature) (hb : hessianBound field point curvature) :
    length (normalVariation field point direction) ≤ curvature * length direction := by
  let changeVec := normalVariation field point direction
  let mag := length (grad field point)
  have hne : length (grad field point) ≠ 0 := by linarith
  have ht : IsTangent point changeVec := tangent_mem hx _
  have hperp : pairing (grad field point) changeVec = 0 := by
    rw [grad_eq_length_normal hne, cylPair_smul_left, normal_variation_orthogonal hx hg hne, mul_zero]
  have hder : fderiv ℝ (unitNormal field) point direction = mag⁻¹ • fderiv ℝ (grad field) point direction +
      fderiv ℝ (fun y => (length (grad field y))⁻¹) point direction • grad field point := by
    exact DFunLike.congr_fun (fderiv_fun_smul (c := fun y => (length (grad field y))⁻¹)
      ((length_grad_diff hg hne).inv hne) hg) direction
  have hid : length changeVec ^ 2 = mag⁻¹ * hessian field point direction changeVec := calc
    _ = pairing (fderiv ℝ (unitNormal field) point direction) changeVec :=
      (length_sq changeVec).trans (pair_tangent_left ht _)
    _ = _ := by
      rw [hder]
      change pairingForm (_ + _) changeVec = _
      rw [map_add, LinearMap.add_apply]
      change pairing (_ • _) changeVec + pairing (_ • _) changeVec = _
      rw [cylPair_smul_left, cylPair_smul_left, hperp, mul_zero, add_zero]
      simp only [hessian, tangent_fixed hd, tangent_fixed ht]
  have he : mag * length changeVec ^ 2 = hessian field point direction changeVec := by
    rw [hid, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hle := (le_abs_self _).trans (hb direction changeVec)
  have hs : length changeVec ^ 2 ≤ mag * length changeVec ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hq
  rw [he, sq] at hs
  by_cases hzero : length changeVec = 0
  · change length changeVec ≤ _
    rw [hzero]; exact mul_nonneg hK (length_nonneg _)
  · exact le_of_mul_le_mul_right (hs.trans hle) (lt_of_le_of_ne (length_nonneg _) (Ne.symm hzero))

theorem weight_deriv {graph : LevelGraph size} (hx : inner ℝ point.2 point.2 = 1)
    (hd : direction = graph.surfaceGrad graph.distance point)
    (hg : DifferentiableAt ℝ (grad graph.distance) point) (hn : DifferentiableAt ℝ (grad graph.defining) point)
    (hq : length (grad graph.defining point) ≠ 0) :
    fderiv ℝ (fun y => pairing (grad graph.distance y) (unitNormal graph.defining y)) point direction =
      pairing direction (normalVariation graph.defining point direction) +
      hessian graph.distance point direction (unitNormal graph.defining point) := by
  have ht : IsTangent point direction := hd ▸ surface_grad_mem hx _
  rw [pair_deriv hg (normal_diff hn hq), hessian, tangent_fixed ht, tangent_fixed (normal_mem hx _)]
  congr 1
  conv_rhs => lhs; rw [hd, surface_grad_eq hx]
  rw [cylPair_sub_left, cylPair_smul_left, normal_variation_orthogonal hx hn hq, mul_zero, sub_zero,
    normalVariation, pair_tangent_right (grad_mem hx _)]

end Cartan.AngularCylinder.Contact
