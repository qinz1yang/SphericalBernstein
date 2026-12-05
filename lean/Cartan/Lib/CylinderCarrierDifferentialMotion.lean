import Cartan.Lib.AngularRegularLevelCurves
import Cartan.Lib.CylinderOrthogonalTrace
import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.CylinderCarrierDifferentialMotion

open AngularCylinder

variable {size : ℕ}

def move (motion : Vector size ≃ₗᵢ[ℝ] Vector size) : Point size ≃L[ℝ] Point size :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr motion.toContinuousLinearEquiv

theorem pair_move (motion : Vector size ≃ₗᵢ[ℝ] Vector size) (left right : Point size) :
    pairing (move motion left) (move motion right) = pairing left right := by
  change _ + ⟪motion left.2, motion right.2⟫_ℝ = _
  rw [motion.inner_map_map]; rfl

theorem tangent_move (motion : Vector size ≃ₗᵢ[ℝ] Vector size) (point vec : Point size) :
    tangent (move motion point) (move motion vec) = move motion (tangent point vec) := by
  apply Prod.ext
  · rfl
  · change motion vec.2 - ⟪motion point.2, motion vec.2⟫_ℝ • motion point.2 = motion (_ - _)
    rw [motion.inner_map_map, map_sub, map_smul]

theorem tangent_iff (motion : Vector size ≃ₗᵢ[ℝ] Vector size) (point vec : Point size) :
    IsCylTangent (move motion point) (move motion vec) ↔ IsCylTangent point vec := by
  unfold IsCylTangent; change (⟪motion point.2, motion vec.2⟫_ℝ = 0) ↔ _
  rw [motion.inner_map_map]

def MotionOn (graph : LevelGraph size) (region : Set (Point size))
    (motion : Vector size ≃ₗᵢ[ℝ] Vector size) (sign : ℝ) : Prop :=
  ∀ point ∈ region, point ∈ graph.carrier → move motion point ∈ graph.carrier ∧
    ∃ across : Point size, IsCylTangent point across ∧ fderiv ℝ graph.defining point across = 1 ∧
      fderiv ℝ graph.defining (move motion point) (move motion across) = sign

variable {graph : LevelGraph size} {region : Set (Point size)} {motion : Vector size ≃ₗᵢ[ℝ] Vector size}
  {sign : ℝ} {point : Point size}

theorem length_ne_of_transverse (member : point ∈ graph.carrier) {across : Point size}
    (tang : IsCylTangent point across) (transverse : fderiv ℝ graph.defining point across = 1) :
    length (grad graph.defining point) ≠ 0 := by
  intro zero
  have sq := length_sq (grad graph.defining point)
  rw [zero,zero_pow (by decide : 2 ≠ 0)] at sq
  have test := dot_grad ((graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds member.1)).differentiableAt
    (by simp)) tang
  rw [eq_zero_of_dot_self sq.symm,transverse] at test
  simpa [pairing] using test

theorem carrier_path (member : point ∈ graph.carrier) {across velocity : Point size}
    (tangentAcross : IsCylTangent point across) (transverse : fderiv ℝ graph.defining point across = 1)
    (tangentVelocity : IsCylTangent point velocity) (kernel : fderiv ℝ graph.defining point velocity = 0) :
    ∃ curve : ℝ → Point size, curve 0 = point ∧ HasDerivAt curve velocity 0 ∧
      ∀ᶠ arg in 𝓝 0, curve arg ∈ graph.carrier := by
  have regular := length_ne_of_transverse member tangentAcross transverse
  have diff := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds member.1)).differentiableAt (by simp)
  have orth : pairing velocity (unitNormal graph.defining point) = 0 := by
    rw [dot_comm,unitNormal,dot_smul_left,dot_grad diff tangentVelocity,kernel,mul_zero]
  obtain ⟨curve,base,_,jet,flat⟩ := regularCylinderLevelCurve member regular tangentVelocity orth
  exact ⟨curve,base,jet,flat⟩

theorem grad_move (law : MotionOn graph region motion sign) (opened : IsOpen region)
    (inside : point ∈ region) (member : point ∈ graph.carrier) :
    grad graph.defining (move motion point) = sign • move motion (grad graph.defining point) := by
  obtain ⟨target,across,tangentAcross,transverse,transported⟩ := law point inside member
  let field := graph.defining
  let transform := move motion
  let first := fderiv ℝ field point
  let second := fderiv ℝ field (transform point)
  have smooth := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds member.1)).differentiableAt (by simp)
  have smoothTarget := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds target.1)).differentiableAt (by simp)
  have vanish (vec : Point size) (tang : IsCylTangent point vec) (zero : first vec = 0) :
      second (transform vec) = 0 := by
    obtain ⟨curve,base,jet,onCarrier⟩ := carrier_path member tangentAcross transverse tang zero
    have limit : Tendsto curve (𝓝 0) (𝓝 point) := base ▸ jet.continuousAt
    have flat : (fun arg => field (transform (curve arg))) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [limit (opened.mem_nhds inside),onCarrier] with arg valid carried
      exact (law (curve arg) valid carried).1.2.2
    have mapped := transform.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 jet
    have computed := smoothTarget.hasFDerivAt.comp_hasDerivAt_of_eq 0 mapped (congrArg transform base).symm
    exact computed.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq flat)
  have tests (vec : Point size) (tang : IsCylTangent point vec) :
      pairing (grad field (transform point)) (transform vec) = sign * pairing (grad field point) vec := by
    rw [dot_grad smoothTarget ((tangent_iff motion point vec).mpr tang), dot_grad smooth tang]
    have zero : first (vec - first vec • across) = 0 := by
      rw [map_sub,map_smul,show first across = 1 from transverse,smul_eq_mul,mul_one,sub_self]
    have tested := vanish _ (tang.sub (tangentAcross.smul _)) zero
    rw [map_sub,map_smul,map_sub,map_smul,show second (transform across) = sign from transported,smul_eq_mul] at tested
    change second (transform vec) = sign * first vec
    linarith only [tested]
  let diff := grad field (transform point) - sign • transform (grad field point)
  let vec := transform.symm diff
  have recover : transform vec = diff := transform.apply_symm_apply diff
  have tang : IsCylTangent point vec := (tangent_iff motion point vec).mp (by
    change IsCylTangent (transform point) (transform vec)
    rw [recover]
    exact (grad_mem target.2.1 field).sub (((tangent_iff motion point _).mpr (grad_mem member.2.1 field)).smul sign))
  apply sub_eq_zero.mp
  apply eq_zero_of_dot_self
  change pairing diff diff = 0
  conv_lhs => rhs; rw [← recover]
  simp only [diff,dot_sub_left,dot_smul_left]
  rw [show pairing (transform (grad field point)) (transform vec) = _ from pair_move motion _ _,tests vec tang,sub_self]

theorem dgrad_move (law : MotionOn graph region motion sign) (opened : IsOpen region)
    (inside : point ∈ region) (member : point ∈ graph.carrier) {vec : Point size}
    (tang : IsCylTangent point vec) (kernel : fderiv ℝ graph.defining point vec = 0) :
    fderiv ℝ (grad graph.defining) (move motion point) (move motion vec) =
      sign • move motion (fderiv ℝ (grad graph.defining) point vec) := by
  obtain ⟨target,across,tangentAcross,transverse,_⟩ := law point inside member
  obtain ⟨curve,base,jet,onCarrier⟩ := carrier_path member tangentAcross transverse tang kernel
  let transform := move motion
  let gradient := grad graph.defining
  have limit : Tendsto curve (𝓝 0) (𝓝 point) := base ▸ jet.continuousAt
  have equal : (fun arg => gradient (transform (curve arg))) =ᶠ[𝓝 0] fun arg => sign • transform (gradient (curve arg)) := by
    filter_upwards [limit (opened.mem_nhds inside), onCarrier] with arg hreg hmem
    exact grad_move law opened hreg hmem
  have regular {pos : Point size} (mem : pos ∈ graph.carrier) : DifferentiableAt ℝ gradient pos :=
    (gradSmoothAt (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds mem.1))).differentiableAt (by simp)
  have mapped := transform.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 jet
  have left := (regular target).hasFDerivAt.comp_hasDerivAt_of_eq 0 mapped (congrArg transform base).symm
  have first := (regular member).hasFDerivAt.comp_hasDerivAt_of_eq 0 jet base.symm
  have right := (transform.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 first).const_smul sign
  exact left.unique (right.congr_of_eventuallyEq equal)

end Cartan.CylinderCarrierDifferentialMotion
