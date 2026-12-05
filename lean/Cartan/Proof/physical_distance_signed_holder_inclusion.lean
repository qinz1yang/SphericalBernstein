import Cartan.Spec.physical_distance_signed_holder_inclusion
import Cartan.Lib.PhysicalHolderCompactness
import Cartan.Lib.PhysicalHolderTraceModel

noncomputable section

namespace Cartan.Proof

open Set Metric Function PhysicalHolderJetBounds PhysicalHolderInclusionBounds PhysicalHolderCompactness
open PhysicalHolderTraceModel PhysicalDistanceSchauder

private def traceInclusion {dim : ℕ} {center : PhysicalCenter} (geo : Geometry dim center) :
    (fixedSigned geo 2) →L[ℝ] (fixedSigned geo 0) :=
  (((lower.comp (fixedSigned geo 2).subtype).codRestrict (fixedSigned geo 0)
    (fun v => v.property)) : (fixedSigned geo 2) →ₗ[ℝ] (fixedSigned geo 0)).mkContinuous 4
    (fun v => norm_lower_le v.val)

theorem physical_distance_signed_holder_inclusion : Cartan.Spec.physical_distance_signed_holder_inclusion := by
  intro dim center normal tube
  obtain ⟨geo⟩ := geometry_exists tube
  let incl := traceInclusion geo
  refine ⟨traceSpace geo (order := 2) le_rfl, traceSpace geo (order := 0) (by decide), incl, ?_, fun _ _ _ => rfl⟩
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall incl.toLinearMap (r := 1) zero_lt_one).2
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
  apply (totallyBounded_supportedUnitLipschitz geo.compact.isCompact).subset
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have bound : ‖v.val‖ ≤ 1 := by
    rw [mem_closedBall, dist_zero_right] at hv
    exact hv
  refine ⟨?_, fun p => (PhysicalHolderAmbient.norm_contDiffHolderSpace_apply_le v.val p).trans bound, ?_⟩
  · intro p hp
    apply subset_closure
    intro zero
    apply hp
    change valueMap v.val p = 0
    rw [congrFun v.property.2 p]
    change geo.cut p * _ = 0
    rw [zero, zero_mul]
  · have lip := (ambient_lipschitz v.val).weaken (show ‖v.val‖₊ ≤ 1 from NNReal.coe_le_coe.mp bound)
    exact lip

end Cartan.Proof
