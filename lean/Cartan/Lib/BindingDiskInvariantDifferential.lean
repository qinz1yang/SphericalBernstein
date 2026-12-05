import Cartan.Lib.FoldedBindingMatrix
import Cartan.Proof.cartan_normal_sign_forces_scalar_equator

noncomputable section

open Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.BindingDiskInvariantDifferential

open FoldedBindingMatrix

theorem invariant_functional_zero (functional : Vec 5 →L[ℝ] ℝ)
    (fixed : ∀ rotation vector, functional (action rotation vector) = functional vector) : functional = 0 := by
  let vector := (InnerProductSpace.toDual ℝ (Vec 5)).symm functional
  have rep (other : Vec 5) : ⟪vector,other⟫_ℝ = functional other := InnerProductSpace.toDual_symm_apply
  have invariantVector (rotation : Rotation) : action rotation vector = vector := by
    have normEq := (action rotation).norm_map vector
    have cross : ⟪vector,action rotation vector⟫_ℝ = ‖vector‖ ^ 2 := by
      rw [rep, fixed, ← rep, real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      have eqn := norm_sub_sq_real vector (action rotation vector)
      rw [cross, normEq, norm_sub_rev] at eqn
      nlinarith only [eqn, norm_nonneg (action rotation vector - vector)]))
  have zeroMatrix : frame vector = 0 := by
    apply Proof.NormalEquator.matrix_eq_zero
    intro rotation
    left
    have eqn := congrArg frame (invariantVector rotation)
    change frame (frame.symm _) = _ at eqn
    rw [frame.apply_symm_apply] at eqn
    exact congrArg Subtype.val eqn
  have zeroVector := (map_eq_zero_iff frame frame.injective).mp zeroMatrix
  ext other
  rw [← rep, zeroVector, inner_zero_left]; rfl

theorem fderiv_zero {scalar : Vec 5 → ℝ} (diff : DifferentiableAt ℝ scalar 0)
    (fixed : ∀ rotation, ∀ᶠ vector in 𝓝 (0 : Vec 5), scalar (action rotation vector) = scalar vector) :
    fderiv ℝ scalar 0 = 0 := by
  apply invariant_functional_zero
  intro rotation vector
  have atZero : HasFDerivAt scalar (fderiv ℝ scalar 0) (action rotation 0) := by
    rw [map_zero]; exact diff.hasFDerivAt
  have comp := atZero.comp 0 (action rotation).toContinuousLinearMap.hasFDerivAt
  have same : scalar ∘ action rotation =ᶠ[𝓝 0] scalar := fixed rotation
  have eqn := (comp.congr_of_eventuallyEq same.symm).fderiv
  exact (congrArg (fun map : Vec 5 →L[ℝ] ℝ => map vector) eqn).symm

end Cartan.BindingDiskInvariantDifferential
