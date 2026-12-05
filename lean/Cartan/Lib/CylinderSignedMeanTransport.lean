import Cartan.Lib.CylinderCarrierDifferentialMotion
import Cartan.Lib.AngularBochnerFrames
import Cartan.Lib.AngularCylinderContactHessian
import Cartan.Lib.AngularCylinderContactNormal

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.CylinderSignedMeanTransport

open AngularCylinder CylinderCarrierDifferentialMotion

variable {size : ℕ} {graph : LevelGraph size} {point : Point size}

abbrev entry (graph : LevelGraph size) (point vec : Point size) :=
  hessian graph.defining point (levelProjection graph.defining point vec) (levelProjection graph.defining point vec)

private theorem spatial_trace (motion : Vector size ≃ₗᵢ[ℝ] Vector size) (graph : LevelGraph size) (point : Point size) :
    (∑ index : Fin size, entry graph point (0,EuclideanSpace.single index 1)) =
      ∑ index : Fin size, entry graph point (0,motion (EuclideanSpace.single index 1)) := by
  let project := (Bochner.projCL graph point).comp (ContinuousLinearMap.inr ℝ ℝ (Vector size))
  let hess := Contact.hessianMap graph.defining point
  let bil := ((hess.precompR (Vector size)).flip project).comp project
  let op := (InnerProductSpace.toDual ℝ (Vector size)).symm.toLinearEquiv.toLinearMap.comp bil.toLinearMap
  have diag (vec : Vector size) : ⟪vec,op vec⟫_ℝ = entry graph point (0,vec) := by
    change ⟪vec,(InnerProductSpace.toDual ℝ (Vector size)).symm (bil vec)⟫_ℝ = _
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
    change Contact.hessianMap graph.defining point (Bochner.projCL graph point (0,vec)) (Bochner.projCL graph point (0,vec)) = _
    rw [Contact.hessianMap_apply, Bochner.projCL_apply]
  let basis := EuclideanSpace.basisFun (Fin size) ℝ
  simpa only [diag, OrthonormalBasis.map_apply,basis,EuclideanSpace.basisFun_apply] using
    (op.trace_eq_sum_inner basis).symm.trans (op.trace_eq_sum_inner (basis.map motion))

theorem weightedMean_motion {motion : Vector size ≃ₗᵢ[ℝ] Vector size} {sign : ℝ} {region : Set (Point size)}
    (law : MotionOn graph region motion sign) (signSq : sign * sign = 1) (opened : IsOpen region)
    (inside : point ∈ region) (member : point ∈ graph.carrier) (drift : ℝ → ℝ) :
    weightedMean drift graph.defining (move motion point) = sign * weightedMean drift graph.defining point := by
  let target := move motion point
  let field := graph.defining
  have gradLaw := grad_move law opened inside member
  have magnitude : length (grad field target) = length (grad field point) := by
    change length (grad graph.defining (move motion point)) = length (grad graph.defining point)
    simp only [length,gradLaw,dot_smul_left,dot_smul_right,pair_move,← mul_assoc,signSq,one_mul]
  have normal : unitNormal field target = sign • move motion (unitNormal field point) := by
    change (length (grad field target))⁻¹ • grad field target = _
    rw [magnitude,show grad field target = _ from gradLaw,unitNormal,map_smul,smul_comm]
  have projection (vec : Point size) : levelProjection field target (move motion vec) =
      move motion (levelProjection field point vec) := by
    dsimp only [levelProjection]
    rw [show tangent target (move motion vec) = _ from tangent_move motion point vec,normal,
      dot_smul_right, pair_move,map_sub,map_smul,smul_smul]
    congr 2
    linear_combination pairing (tangent point vec) (unitNormal field point) * signSq
  obtain ⟨_,across,tang,transverse,_⟩ := law point inside member
  have nonzero := length_ne_of_transverse member tang transverse
  have test (vec : Point size) : entry graph target (move motion vec) = sign * entry graph point vec := by
    let velocity := levelProjection field point vec
    obtain ⟨tanVelocity,orth⟩ := regularLevel_projection_tangent member.2.1 nonzero vec
    have diff := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds member.1)).differentiableAt (by simp)
    have kernel : fderiv ℝ field point velocity = 0 := by
      rw [← dot_grad diff tanVelocity, grad_eq_length_normal (lt_of_le_of_ne (length_nonneg _) nonzero.symm),
        dot_smul_left,dot_comm (unitNormal _ _), show pairing velocity (unitNormal field point) = 0 from orth,mul_zero]
    have jet := dgrad_move law opened inside member tanVelocity kernel
    have tanTarget := (tangent_iff motion point velocity).mpr tanVelocity
    change hessian field target (levelProjection field target _) (levelProjection field target _) = _
    rw [projection]
    change pairing (fderiv ℝ (grad field) target (tangent target (move motion velocity))) (tangent target (move motion velocity)) =
      sign * pairing (fderiv ℝ (grad field) point (tangent point velocity)) (tangent point velocity)
    rw [tangent_fixed tanTarget,tangent_fixed tanVelocity,show fderiv ℝ (grad field) target (move motion velocity) = _ from jet,
      dot_smul_left,pair_move]
  have time := test (1,0)
  have fixed : move motion ((1,0) : Point size) = (1,0) := Prod.ext rfl (map_zero motion)
  rw [fixed] at time
  have spatial := spatial_trace motion graph target
  have mapped (vec : Vector size) : (0,motion vec) = move motion (0,vec) := rfl
  simp_rw [mapped,test] at spatial
  rw [← Finset.mul_sum] at spatial
  change 0 - (entry graph target (1,0) + _) / length (grad field target) - drift point.1 * (unitNormal field target).1 = _
  rw [time,spatial,magnitude,normal]
  change _ - drift point.1 * (sign * (unitNormal field point).1) = sign * (0 - (entry graph point (1,0) + _) / _ - _)
  ring

theorem weightedMean_continuousAt {field : Point size → ℝ} {drift : ℝ → ℝ}
    (smooth : ContDiffAt ℝ ∞ field point) (regular : length (grad field point) ≠ 0)
    (driftCont : ContinuousAt drift point.1) : ContinuousAt (weightedMean drift field) point := by
  have gradDiff := (gradSmoothAt smooth).differentiableAt (by simp)
  have normal := (Contact.normal_diff gradDiff regular).continuousAt
  have tangentCont (vec : Point size) : ContinuousAt (fun pos : Point size => tangent pos vec) point := by
    simp only [← Contact.tangentMap_apply]
    exact (Contact.tangentMap_diff.continuousAt.clm_apply continuousAt_const)
  have project (vec : Point size) : ContinuousAt (fun pos => levelProjection field pos vec) point := by
    have coeff := Contact.cylPairMap.continuous.continuousAt.comp (tangentCont vec)
    exact (tangentCont vec).sub ((coeff.clm_apply normal).smul normal)
  have each (vec : Point size) : ContinuousAt (fun pos => hessian field pos (levelProjection field pos vec)
      (levelProjection field pos vec)) point := by
    simp only [← Contact.hessianMap_apply]
    exact (((Contact.hessianMap_diff smooth).continuousAt.clm_apply (project vec)).clm_apply (project vec))
  exact (continuousAt_const.sub (((each (1,0)).add (tendsto_finsetSum Finset.univ (fun index _ =>
    each (0,EuclideanSpace.single index 1)))).div (Contact.length_grad_diff gradDiff regular).continuousAt regular)).sub
    ((driftCont.comp continuousAt_fst).mul normal.fst)

end Cartan.CylinderSignedMeanTransport
