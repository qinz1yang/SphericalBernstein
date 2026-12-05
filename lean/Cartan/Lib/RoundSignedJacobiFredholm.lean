import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.PhysicalHolderCompactness
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

noncomputable section

open Set Metric Function

namespace Cartan.RoundSignedJacobiFredholm

open FoldedGateNormalChart SignedNormalHolderChart PhysicalHolderJetBounds
open PhysicalHolderInclusionBounds PhysicalHolderCompactness

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} (collar : Collar dim surface)

theorem section_ext {order : ℕ} {left right : collar.sections order}
    (agree : EqOn (collar.rep left) (collar.rep right) (Round.inSpace surface)) : left = right := by
  apply Subtype.ext
  apply PhysicalHolderAmbient.contDiffHolderSpace_ext
  intro point
  rw [show left.val point = _ from left.property.2 point,
    show right.val point = _ from right.property.2 point]
  by_cases zero : collar.cutoff point = 0
  · simp [zero]
  · exact congrArg (collar.cutoff point * ·) (agree (collar.maps (collar.inside (subset_tsupport _ zero))))

theorem section_support {order : ℕ} (height : collar.sections order) :
    support (collar.rep height) ⊆ tsupport collar.cutoff := by
  intro point member
  apply subset_tsupport
  intro zero
  apply member
  exact (height.property.2 point).trans (by rw [zero, zero_mul])

def inclusion : collar.sections 2 →L[ℝ] collar.sections 0 :=
  (((lower.comp (collar.sections 2).subtype).codRestrict (collar.sections 0)
    (fun height => height.property)) : collar.sections 2 →ₗ[ℝ] collar.sections 0).mkContinuous 4
    (fun height => norm_lower_le height.val)

theorem inclusion_rep (height : collar.sections 2) :
    collar.rep (inclusion collar height) = collar.rep height := rfl

theorem inclusion_compact : IsCompactOperator (inclusion collar) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (inclusion collar).toLinearMap
    (r := 1) zero_lt_one).2
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
  apply (totallyBounded_supportedUnitLipschitz collar.compactCutoff.isCompact).subset
  rintro _ ⟨_, ⟨height, member, rfl⟩, rfl⟩
  have bound : ‖height.val‖ ≤ 1 := by
    rw [mem_closedBall, dist_zero_right] at member
    exact member
  exact ⟨section_support collar height,
    fun point => (PhysicalHolderAmbient.norm_contDiffHolderSpace_apply_le height.val point).trans bound,
    (ambient_lipschitz height.val).weaken (NNReal.coe_le_coe.mp bound)⟩

variable {collar} {normal : Vec (dim + 6) → Vec (dim + 6)} {force : Vec (dim + 6) → ℝ}
  {time : unitInterval} {operator : collar.sections 2 →L[ℝ] collar.sections 0}

theorem eq_zero_of_smooth_kernel (kernel : JacobiKernelZero dim surface normal force time)
    (action : JacobiAction collar normal force time operator) {height : collar.sections 2}
    (smooth : Round.SmoothAlong (dim + 4) (Round.inSpace surface) (collar.rep height))
    (vanishes : operator height = 0) : height = 0 := by
  apply section_ext collar
  apply kernel (collar.rep height) smooth height.property.1
  intro point patch atPatch
  apply sub_eq_zero.mp
  rw [← action height point patch atPatch, vanishes]
  rfl

theorem isInvertible_of_compact_perturbation {Strong Target : Type*}
    [NormedAddCommGroup Strong] [NormedSpace ℝ Strong] [CompleteSpace Strong]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {linearization perturbation : Strong →L[ℝ] Target}
    (trivial : ∀ value, linearization value = 0 → value = 0)
    (compact : IsCompactOperator perturbation) (shifted : (linearization + perturbation).IsInvertible) :
    linearization.IsInvertible := by
  obtain ⟨equiv, equivEq⟩ := shifted
  let part := equiv.symm.toContinuousLinearMap.comp perturbation
  have compactPart : IsCompactOperator part := compact.clm_comp equiv.symm.toContinuousLinearMap
  have factor (value : Strong) : equiv ((1 - part) value) = linearization value := by
    change equiv (value - equiv.symm (perturbation value)) = _
    rw [map_sub, equiv.apply_symm_apply]
    change equiv.toContinuousLinearMap value - _ = _
    rw [equivEq, add_apply, add_sub_cancel_right]
  rcases compactPart.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero with eigen | regular
  · obtain ⟨value, eigenvector⟩ := eigen.exists_hasEigenvector
    have fixed : part value = value := by simpa using eigenvector.apply_eq_smul
    exact (eigenvector.2 (trivial value (by rw [← factor]; simp [fixed]))).elim
  · obtain ⟨unit, unitEq⟩ : IsUnit (1 - part) := by simpa using spectrum.mem_resolventSet_iff.mp regular
    refine ⟨(ContinuousLinearEquiv.ofUnit unit).trans equiv, ?_⟩
    ext value
    change equiv ((unit : Strong →L[ℝ] Strong) value) = linearization value
    rw [unitEq, factor]

theorem isInvertible_of_shift_and_kernel_regular (kernel : JacobiKernelZero dim surface normal force time)
    (action : JacobiAction collar normal force time operator)
    (regular : ∀ height, operator height = 0 →
      Round.SmoothAlong (dim + 4) (Round.inSpace surface) (collar.rep height))
    (shift : ℝ) (shifted : (operator + shift • inclusion collar).IsInvertible) : operator.IsInvertible :=
  isInvertible_of_compact_perturbation
    (fun height zero => eq_zero_of_smooth_kernel kernel action (regular height zero) zero)
    ((inclusion_compact collar).smul shift) shifted

end Cartan.RoundSignedJacobiFredholm
