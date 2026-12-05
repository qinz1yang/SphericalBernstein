import Cartan.Spec.round_collar_schauder_l2_remainder
import Cartan.Lib.CompactLipschitzL2Interpolation
import Cartan.Lib.HausdorffPatchNeighborhoods
import Cartan.Lib.PhysicalHolderInclusionBounds
import Cartan.Proof.round_patch_hausdorff_area_formula

open Set Metric MeasureTheory Topology

namespace Cartan.Proof

theorem round_collar_schauder_l2_remainder : Cartan.Spec.round_collar_schauder_l2_remainder := by
  intro dim surface closed collar operator constant constantPos estimate
  let carrier := Round.inSpace surface
  let measure : Measure (Vec (dim + 6)) := μH[(dim : ℝ) + 4]
  have compact : IsCompact carrier := closed.2.1.image continuous_subtype_val
  have finiteMass : measure carrier < ⊤ := HausdorffPatchNeighborhoods.compact_mass_lt_top
    round_patch_hausdorff_area_formula compact closed.2.2
  have ballMass (center) (inside : center ∈ carrier) (radius : ℝ) (positive : 0 < radius) :
      0 < measure (carrier ∩ ball center radius) := by
    obtain ⟨patch, atPatch⟩ := closed.2.2 center inside
    exact (HausdorffPatchNeighborhoods.local_mass round_patch_hausdorff_area_formula atPatch).2 _
      (inter_mem_nhdsWithin carrier (ball_mem_nhds center positive))
  let radius := (2 * constant)⁻¹
  have radiusPos : 0 < radius := inv_pos.mpr (by positivity)
  have half : constant * radius = 1 / 2 := by
    dsimp [radius]
    field_simp [constantPos.ne'] <;> ring
  obtain ⟨weight, weightNonneg, bound⟩ := CompactLipschitzL2Interpolation.pointwise_bound
    compact finiteMass ballMass radiusPos
  refine ⟨2 * constant * (1 + weight), by positivity, ?_⟩
  intro height smooth
  let trace := RoundSurfaceL2.traceNorm surface (collar.rep height)
  have traceNonneg : 0 ≤ trace := Real.sqrt_nonneg _
  have pointwise : ∀ point ∈ carrier, |collar.rep height point| ≤ radius * ‖height‖ + weight * trace :=
    bound (PhysicalHolderInclusionBounds.ambient_lipschitz height.val)
  have initial := estimate height _ smooth pointwise
  have halfHeight : constant * (radius * ‖height‖) = (1 / 2 : ℝ) * ‖height‖ := by
    rw [← mul_assoc, half]
  calc
    ‖height‖ ≤ 2 * constant * (‖operator height‖ + weight * trace) := by
      linarith only [initial, halfHeight]
    _ ≤ 2 * constant * (1 + weight) * (‖operator height‖ + trace) := by
      rw [mul_assoc (2 * constant)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_nonneg weightNonneg (norm_nonneg (operator height)), traceNonneg]

end Cartan.Proof
