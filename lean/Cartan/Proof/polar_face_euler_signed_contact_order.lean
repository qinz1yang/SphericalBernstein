import Cartan.Spec.polar_face_euler_signed_contact_order
import Cartan.Proof.folded_binding_open_euler_order.Forms
import Cartan.Proof.polar_face_euler_signed_contact_order.Convexity
import Cartan.Proof.polar_face_euler_signed_contact_order.Faces
import Cartan.Proof.polar_face_euler_signed_contact_order.Flux

noncomputable section

open Filter Topology Set

namespace Cartan.PolarFaceContactOrder

open AxialFocalWeightedEuler (Density RegularDensity EvenAxes faceEuler slope width)
open BindingOpenEuler (Plane Jet Hess firstJet slopeRow vertical radial angular maximum_jets form_contraction)
open FoldedContactFrameCalculus (axisVector)

theorem unsigned_order {domain : Set Plane} {density : Density} {mass upper lower : Plane → ℝ}
    {point : Plane} (order : ℕ) (member : point ∈ domain) (regular : RegularDensity domain density mass)
    (upperEven : EvenAxes upper) (lowerEven : EvenAxes lower) (upperSmooth : ContDiffAt ℝ 2 upper point)
    (lowerSmooth : ContDiffAt ℝ 2 lower point) (same : upper point = lower point)
    (inside : |upper point| < width) (maximum : IsLocalMax (upper - lower) point) :
    faceEuler order density mass upper point ≤ faceEuler order density mass lower point := by
  obtain ⟨gradient, negative⟩ := maximum_jets upperSmooth lowerSmooth maximum
  have jetEq : firstJet upper point = firstJet lower point := by simp only [firstJet, same, gradient]
  have slopeEq : slope upper point = slope lower point := by
    rw [slope_eq_jet (upperSmooth.differentiableAt (by decide)), slope_eq_jet (lowerSmooth.differentiableAt (by decide)), jetEq]
  have joint : ContDiffAt ℝ 2 density (firstJet upper point) := regular.smooth point member _ inside _
  have otherJoint := jetEq ▸ joint
  let tensor := Hess density (firstJet upper point)
  let delta := Hess upper point - Hess lower point
  have positive (direction : Plane) : 0 ≤ tensor (vertical direction) (vertical direction) :=
    slope_hessian_nonneg regular member inside _ direction
  have gap (index : Fin 2) : rate density upper index point - rate density lower index point =
      tensor (vertical (delta (axisVector index) radial, delta (axisVector index) angular)) (vertical (axisVector index)) := by
    let direction := axisVector index
    let value := fderiv ℝ lower point direction
    have inputs : ((direction, value, slopeRow upper point direction) : Jet) -
        (direction, value, slopeRow lower point direction) = vertical (delta direction radial, delta direction angular) := by
      ext <;> simp [vertical, slopeRow, delta]
    rw [rate_eq upperSmooth joint, rate_eq lowerSmooth otherJoint, ← jetEq, gradient]
    change tensor (direction, value, slopeRow upper point direction) (vertical direction) -
      tensor (direction, value, slopeRow lower point direction) (vertical direction) = _
    rw [← inputs, map_sub] <;> rfl
  have sym : delta angular radial = delta radial angular := by
    change Hess upper point angular radial - Hess lower point angular radial = _
    rw [(upperSmooth.isSymmSndFDerivAt (by norm_num)).eq angular radial,
      (lowerSmooth.isSymmSndFDerivAt (by norm_num)).eq angular radial]
    rfl
  have contracted := form_contraction tensor delta ((joint.isSymmSndFDerivAt (by norm_num)).eq _ _) sym positive negative
  rw [← gap 0, ← gap 1] at contracted
  have sumLe : rate density upper 0 point + rate density upper 1 point ≤
      rate density lower 0 point + rate density lower 1 point := by linarith only [contracted]
  have sameFlux (index : Fin 2) : component density upper index point = component density lower index point := by
    simp only [component, slopeEq, same]
  let axial := fun field : Plane → ℝ => if point.1 = 0 then rate density field 0 point else component density field 0 point / point.1
  let focal := fun field : Plane → ℝ => if point.2 = 0 then rate density field 1 point else component density field 1 point / point.2
  have axialLe : axial upper ≤ axial lower := by
    by_cases wall : point.1 = 0
    · simp only [axial, ite_eq_left wall]
      apply sub_nonpos.mp
      rw [gap]
      have vanish : delta radial angular = 0 := by
        change Hess upper point radial angular - Hess lower point radial angular = 0
        rw [radial_mixed upperSmooth upperEven wall, radial_mixed lowerSmooth lowerEven wall, sub_self]
      change tensor (vertical (delta radial radial, delta radial angular)) (vertical radial) ≤ 0
      rw [vanish, show vertical (delta radial radial, 0) = delta radial radial • vertical radial by
        ext <;> simp [vertical, radial, axisVector], map_smul]
      exact mul_nonpos_of_nonpos_of_nonneg (negative radial) (positive radial)
    · simp only [axial, ite_eq_right wall, sameFlux, le_refl]
  have focalLe : focal upper ≤ focal lower := by
    by_cases wall : point.2 = 0
    · simp only [focal, ite_eq_left wall]
      apply sub_nonpos.mp
      rw [gap]
      have vanish : delta angular radial = 0 := by
        change Hess upper point angular radial - Hess lower point angular radial = 0
        rw [angular_mixed upperSmooth upperEven wall, angular_mixed lowerSmooth lowerEven wall, sub_self]
      change tensor (vertical (delta angular radial, delta angular angular)) (vertical angular) ≤ 0
      rw [vanish, show vertical (0, delta angular angular) = delta angular angular • vertical angular by
        ext <;> simp [vertical, angular, axisVector], map_smul]
      exact mul_nonpos_of_nonpos_of_nonneg (negative angular) (positive angular)
    · simp only [focal, ite_eq_right wall, sameFlux, le_refl]
  let direct := fun field : Plane → ℝ => deriv (fun value => density (point, value, slope field point)) (field point)
  have sameDirect : direct upper = direct lower := by simp only [direct, slopeEq, same]
  change (_ / mass point) ≤ (_ / mass point)
  apply (div_le_div_iff_of_pos_right (regular.positive point member)).mpr
  change rate density upper 0 point + rate density upper 1 point - direct upper + order * axial upper + focal upper ≤
    rate density lower 0 point + rate density lower 1 point - direct lower + order * axial lower + focal lower
  rw [sameDirect]
  exact add_le_add (add_le_add (sub_le_sub_right sumLe _) (mul_le_mul_of_nonneg_left axialLe (Nat.cast_nonneg order))) focalLe

end Cartan.PolarFaceContactOrder

namespace Cartan.Proof

open PolarFaceContactOrder AxialFocalWeightedEuler

theorem polar_face_euler_signed_contact_order : Cartan.Spec.polar_face_euler_signed_contact_order := by
  intro order domain density mass left right point amp _ member regular leftEven rightEven leftSmooth rightSmooth same inside nonzero maximum
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · have localOrder : IsLocalMax (right - left) point := by
      filter_upwards [maximum] with loc bound
      change amp * (left loc - right loc) ≤ amp * (left point - right point) at bound
      change right loc - left loc ≤ right point - left point
      linarith only [(mul_le_mul_left_of_neg neg).mp bound]
    have orderAtPoint := unsigned_order order member regular rightEven leftEven rightSmooth leftSmooth same.symm (same ▸ inside) localOrder
    exact mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr orderAtPoint)
  · have localOrder : IsLocalMax (left - right) point := by
      filter_upwards [maximum] with loc bound
      exact (mul_le_mul_iff_right₀ pos).mp bound
    have orderAtPoint := unsigned_order order member regular leftEven rightEven leftSmooth rightSmooth same inside localOrder
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr orderAtPoint)

end Cartan.Proof
