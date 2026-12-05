import Cartan.Lib.AngularCylinderContactGeometry
import Cartan.Lib.CylinderProjectedVectors

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Cartan.CoreSlabRayGradient

open AngularCylinder

def residual {size : ℕ} (graph : LevelGraph size) (point : Point size) :=
  grad graph.distance point - grad graph.defining point

theorem along_curve {size : ℕ} {graph : LevelGraph size} {curve : ℝ → Point size}
    {point velocity : Point size} {site value : ℝ} (start : curve site = point)
    (member : point ∈ graph.tube) (motion : HasDerivAt curve velocity site)
    (unit : ∀ᶠ arg in 𝓝 site, ‖(curve arg).2‖ = 1)
    (restriction : HasDerivAt (fun arg => graph.distance (curve arg) - graph.defining (curve arg)) value site) :
    pairing (residual graph point) velocity = value := by
  subst point
  have angular := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt site motion
  change HasDerivAt (fun arg => (curve arg).2) velocity.2 site at angular
  have square := angular.inner ℝ angular
  have constancy : (fun arg => ⟪(curve arg).2,(curve arg).2⟫_ℝ) =ᶠ[𝓝 site] fun _ => 1 := by
    filter_upwards [unit] with arg hs
    simp [hs]
  have zero := square.unique ((hasDerivAt_const site (1 : ℝ)).congr_of_eventuallyEq constancy)
  have tangent : IsCylTangent (curve site) velocity := by
    unfold IsCylTangent
    linarith only [zero, real_inner_comm velocity.2 (curve site).2]
  have near := graph.tube_open.mem_nhds member
  have distDiff := ((graph.smooth_distance _ member).contDiffAt near).differentiableAt (by simp)
  have defDiff := ((graph.smooth_defining _ member).contDiffAt near).differentiableAt (by simp)
  rw [residual, dot_sub_left, dot_grad distDiff tangent, dot_grad defDiff tangent]
  exact ((distDiff.hasFDerivAt.comp_hasDerivAt site motion).sub
    (defDiff.hasFDerivAt.comp_hasDerivAt site motion)).unique restriction

theorem continuous_length_at {size : ℕ} {graph : LevelGraph size} {point : Point size}
    (member : point ∈ graph.tube) : ContinuousAt (fun arg => length (residual graph arg)) point := by
  have near := graph.tube_open.mem_nhds member
  have distGrad := (gradSmoothAt ((graph.smooth_distance _ member).contDiffAt near)).continuousAt
  have defGrad := (gradSmoothAt ((graph.smooth_defining _ member).contDiffAt near)).continuousAt
  have reg : ContinuousAt (residual graph) point := distGrad.sub defGrad
  change ContinuousAt (fun arg => Real.sqrt ((residual graph arg).1 * (residual graph arg).1 +
    inner ℝ (residual graph arg).2 (residual graph arg).2)) point
  exact ((reg.fst.mul reg.fst).add (reg.snd.inner reg.snd)).sqrt

theorem projection_of_close {size : ℕ} {graph : LevelGraph size} {point : Point size}
    (member : point ∈ graph.carrier) {bound : ℝ} (small : bound < 1)
    (close : length (residual graph point) ≤ bound) :
    graph.positivePairing point ∧ graph.slope point ≤ bound := by
  let distance := grad graph.distance point
  let defining := grad graph.defining point
  let normal := unitNormal graph.defining point
  let error := distance - defining
  have ge : 1 ≤ length distance := angular_unit_length member
  have cs := (le_abs_self _).trans (Contact.pair_abs_le distance error)
  have pos : 0 < pairing distance defining := by
    change pairing distance (distance - defining) ≤ length distance * length error at cs
    rw [dot_sub_right, ← length_sq] at cs
    have strict := mul_lt_mul_of_pos_left (lt_of_le_of_lt close (small.trans_le ge))
      (lt_of_lt_of_le zero_lt_one ge)
    change length distance * length error < _ at strict
    nlinarith only [cs,strict]
  have dn : length defining ≠ 0 := by
    intro zero
    have hz := length_sq defining
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at hz
    have eqn := eq_zero_of_dot_self hz.symm
    rw [eqn] at pos
    simp [pairing] at pos
  have oriented : 0 < pairing distance normal := by
    change 0 < pairing distance ((length defining)⁻¹ • defining)
    rw [dot_smul_right]
    exact mul_pos (inv_pos.mpr (lt_of_le_of_ne (length_nonneg _) dn.symm)) pos
  have normSq : pairing normal normal = 1 := Contact.normalized_self dn
  have normalEq : defining = length defining • normal := Contact.grad_eq_length_normal dn
  have fixed := tangent_fixed (grad_mem member.2.1 graph.distance)
  change graph.positivePairing point ∧ length (tangent point distance - pairing (tangent point distance) normal • normal) ≤ bound
  rw [show tangent point distance = distance from fixed]
  refine ⟨oriented, le_trans ?_ close⟩
  change length (distance - pairing distance normal • normal) ≤ length (distance - defining)
  apply (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mp
  rw [length_sq, length_sq]
  conv_rhs => rw [normalEq]
  simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, normSq, mul_one,
    dot_comm normal distance]
  nlinarith only [sq_nonneg (pairing distance normal - length defining)]

end Cartan.CoreSlabRayGradient
