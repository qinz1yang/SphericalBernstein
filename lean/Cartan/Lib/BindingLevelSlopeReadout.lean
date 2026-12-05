import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.BindingLevelPhysicalVelocity
import Cartan.Lib.FoldedBracketingRadial

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.BindingLevelSlopeReadout

open AngularCylinder FoldedSharpLevelCoordinates FoldedBindingMatrix BindingLevelRayDifferential

theorem time_bound {param : ℝ} (positive : 0 < param) {sectionMap : Field (Vec 4)} {height : Field ℝ}
    {graph : LevelGraph 6} (pres : Presentation param sectionMap height graph) {logq label amp time : ℝ}
    (valid : label ∈ SharpContinuation.labels) (band : |amp| < 1/2^22)
    (timeEq : |time| = stripTime param (Real.exp logq)) (rotation : Rotation) {vel : Vec 6}
    (der : HasDerivAt (fun value => orbitRay sectionMap rotation value label amp) vel logq) :
    |(grad graph.distance (time,orbitRay sectionMap rotation logq label amp)).1| ≤ timeRate param logq * ‖vel‖ := by
  let ray := fun value => orbitRay sectionMap rotation value label amp
  let point : Point 6 := (time,ray logq)
  obtain ⟨sign,unit,base⟩ : ∃ sign : ℝ, |sign| = 1 ∧ sign * FoldedBracketingRadial.toTime param logq = time := by
    rcases le_total 0 time with pos | neg
    · exact ⟨1,by norm_num,by simpa only [abs_of_nonneg pos,one_mul,FoldedBracketingRadial.toTime] using timeEq.symm⟩
    · exact ⟨-1,by norm_num,by change -1 * stripTime param (Real.exp logq) = time; rw [← timeEq,abs_of_nonpos neg]; ring⟩
  have signed (val : ℝ) : |sign * FoldedBracketingRadial.toTime param val| = stripTime param (Real.exp val) := by
    have pos : 0 ≤ FoldedBracketingRadial.toTime param val := by
      rw [FoldedBracketingRadial.toTime,stripTime,ite_eq_right positive.ne',Real.arsinh_nonneg_iff]; positivity
    rw [abs_mul,unit,one_mul,abs_of_nonneg pos]; rfl
  let path := fun val => (sign * FoldedBracketingRadial.toTime param val,ray val)
  have pathBase : path logq = point := Prod.ext base rfl
  have data (val : ℝ) := pres.on_ray val label valid amp band rotation _ (signed val)
  have scalar : graph.distance ∘ path = fun _ => amp := funext fun val => (data val).2.2.1
  have sphere : (fun val => ‖ray val‖ ^ 2) = fun _ => (1 : ℝ) := funext fun val => by
    rw [show ‖ray val‖ = 1 from (data val).2.1,one_pow]
  have orth : ⟪point.2,vel⟫_ℝ = 0 := by
    have nr : HasDerivAt (fun val => ‖ray val‖ ^ 2) (2 * ⟪ray logq,vel⟫_ℝ) logq := der.norm_sq
    rw [sphere] at nr
    have zero := nr.unique (hasDerivAt_const logq (1 : ℝ)); change 2 * ⟪point.2,vel⟫_ℝ = 0 at zero; linarith
  have rate := (FoldedBracketingRadial.strip_derivative positive logq).const_mul sign
  let velocity : Point 6 := (sign*(timeRate param logq)⁻¹,vel)
  have diff : HasDerivAt path velocity logq := rate.prodMk der
  have inside : point ∈ graph.tube := pathBase ▸ (data logq).1
  have regular := (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds inside)).differentiableAt (by simp)
  have composed := (show HasFDerivAt graph.distance (fderiv ℝ graph.distance point) (path logq) from pathBase ▸ regular.hasFDerivAt).comp_hasDerivAt logq diff
  rw [scalar] at composed
  have pair := (pairing_grad_apply regular velocity orth).trans (composed.unique (hasDerivAt_const _ _))
  change (grad graph.distance point).1 * (sign * (timeRate param logq)⁻¹) + ⟪(grad graph.distance point).2,vel⟫_ℝ = 0 at pair
  have hrate : 0 < timeRate param logq := zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one positive.le logq)
  have relation : |(grad graph.distance point).1| / timeRate param logq = |⟪(grad graph.distance point).2,vel⟫_ℝ| := by
    have eqn := congrArg abs (eq_neg_of_add_eq_zero_left pair)
    simpa only [abs_neg,abs_mul,abs_inv,abs_of_pos hrate,unit,one_mul,div_eq_mul_inv] using eqn
  change |(grad graph.distance point).1| ≤ _
  rw [mul_comm (timeRate param logq)]
  apply (div_le_iff₀ hrate).mp
  rw [relation]
  simpa only [graph.angular_unit point inside (pres.on_ray logq label valid amp band rotation time timeEq).2.1,one_mul] using abs_real_inner_le_norm (grad graph.distance point).2 vel

theorem slope_bound {graph : LevelGraph 6} {point : Point 6} (member : point ∈ graph.carrier)
    (nonzero : length (grad graph.defining point) ≠ 0) {eps : ℝ} (epsPos : 0 ≤ eps)
    (timeSmall : |(grad graph.distance point).1| ≤ 2*eps)
    (angleSmall : ‖(grad graph.distance point).2 - vertical‖ ≤ eps)
    (tangentSmall : ∀ vel : Point 6, ⟪point.2,vel.2⟫_ℝ = 0 → pairing vel (unitNormal graph.defining point) = 0 →
      |vel.2 (Fin.last 5)| ≤ 2*eps * length vel) : graph.slope point ≤ 5*eps := by
  let distanceGrad := grad graph.distance point
  let normal := unitNormal graph.defining point
  let projected := levelProjection graph.defining point distanceGrad
  have perp := regularLevel_projection_tangent (level := graph.defining) member.2.1 nonzero distanceGrad
  have finalCoord := tangentSmall projected perp.1 perp.2
  have pair : pairing distanceGrad projected = length projected ^ 2 := by
    rw [Contact.len_sq]
    conv_rhs => arg 1; change tangent point distanceGrad - pairing (tangent point distanceGrad) normal • normal
    rw [Contact.pair_sub_left,Contact.pair_smul_left,Contact.pair_comm normal projected,
      show pairing projected normal = 0 from perp.2,mul_zero,sub_zero]
    rw [show tangent point distanceGrad = distanceGrad from Contact.tan_grad point member.2.1 graph.distance]
  have vertEq : ⟪vertical,projected.2⟫_ℝ = projected.2 (Fin.last 5) := by simp [vertical,EuclideanSpace.inner_single_left]
  have split : pairing distanceGrad projected = distanceGrad.1*projected.1 + ⟪distanceGrad.2-vertical,projected.2⟫_ℝ + projected.2 (Fin.last 5) := by
    rw [inner_sub_left,vertEq,pairing]; ring
  have ht : distanceGrad.1 * projected.1 ≤ (2*eps) * length projected := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul timeSmall (BindingLevelPhysicalVelocity.first_le_length _) (abs_nonneg _) (by positivity))
  have ha : ⟪distanceGrad.2-vertical,projected.2⟫_ℝ ≤ eps * length projected :=
    (real_inner_le_norm ..).trans (mul_le_mul angleSmall (Contact.snd_le_len _) (norm_nonneg _) epsPos)
  have last := (le_abs_self _).trans finalCoord
  change length projected ≤ _
  rw [split] at pair
  by_contra! large
  nlinarith only [ht,ha,last,pair,mul_pos (sub_pos.mpr large) (by linarith only [large,epsPos] : 0 < length projected)]

end Cartan.BindingLevelSlopeReadout
