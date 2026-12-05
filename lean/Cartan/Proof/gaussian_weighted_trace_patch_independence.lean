import Cartan.Spec.gaussian_weighted_trace_patch_independence
import Cartan.Lib.RoundPatchCurveTrace

open Cartan.Round Filter Topology
open scoped InnerProductSpace

namespace Cartan.Proof

private theorem gaussian_chart_direction_perp {dim amb : ℕ} {patch : Patch dim amb}
    {normal : Space amb} (perp : ∀ index, ⟪first patch.chart patch.base index, normal⟫_ℝ = 0)
    (direction : Space dim) : ⟪fderiv ℝ patch.chart patch.base direction, normal⟫_ℝ = 0 := by
  unfold first at perp
  rw [← derivative_frame_expansion (fderiv ℝ patch.chart patch.base) direction, sum_inner]
  simp only [real_inner_smul_left, perp, mul_zero, Finset.sum_const_zero]

theorem gaussian_weighted_trace_patch_independence : Cartan.Spec.gaussian_weighted_trace_patch_independence := by
  intro surface point patch other atPatch atOther normal otherNormal unit perp otherUnit otherPerp
  obtain ⟨frame, orthonormal⟩ := exists_orthonormal_chart_frame atPatch.derivative_injective
  let speed := fun index => fderiv ℝ patch.chart patch.base (frame index)
  let accel := fun index => fderiv ℝ (fderiv ℝ patch.chart) patch.base (frame index) (frame index)
  have jets (index : Fin 5) : SurfaceCurveJet surface point (speed index) (accel index) := by
    have lineJet := CurveJet.line patch.base (frame index)
    refine ⟨patch.chart ∘ (fun step : ℝ => patch.base + step • frame index), ?_, ?_⟩
    · simpa only [speed, accel, atPatch.1, map_zero, add_zero] using lineJet.comp atPatch.smoothAt
    · have near : Tendsto (fun step : ℝ => patch.base + step • frame index) (𝓝 0) (𝓝 patch.base) := by
        simpa using lineJet.velocity.continuousAt.tendsto
      exact near.eventually atPatch.locally_mem
  have traced := atOther.trace_curve_frame jets (Fintype.card_fin 5) orthonormal normal
    (fun index => gaussian_chart_direction_perp (patch := patch) perp (frame index))
  have sameMean : mean patch.chart patch.base normal = mean other.chart other.base normal :=
    (mean_eq_sum_hessian_frame atPatch.smoothAt normal frame (Fintype.card_fin 5) orthonormal).trans
      traced.2.symm
  let plane := LinearMap.range (fderiv ℝ other.chart other.base).toLinearMap
  have rank : Module.finrank ℝ plane = 5 :=
    (LinearMap.finrank_range_of_inj atOther.derivative_injective).trans finrank_euclideanSpace_fin
  have normalRank : Module.finrank ℝ planeᗮ = 1 :=
    Submodule.finrank_add_finrank_orthogonal' (by rw [rank, finrank_euclideanSpace_fin])
  have normalMem : normal ∈ planeᗮ := by
    rintro _ ⟨direction, rfl⟩
    exact traced.1 direction
  have otherMem : otherNormal ∈ planeᗮ := by
    rintro _ ⟨direction, rfl⟩
    exact gaussian_chart_direction_perp (patch := other) otherPerp direction
  have nonzero : normal ≠ 0 := fun eq => by simpa [eq] using unit
  rw [eq_span_singleton_of_mem_of_finrank_eq_one normalRank normalMem nonzero] at otherMem
  obtain ⟨scalar, scalarEq⟩ := Submodule.mem_span_singleton.mp otherMem
  have scalarNonzero : scalar ≠ 0 := by
    intro eq
    rw [← scalarEq, eq, zero_smul, norm_zero] at otherUnit
    exact zero_ne_one otherUnit
  rw [sameMean, ← scalarEq, mean_smul_normal, real_inner_smul_right, ← mul_add, mul_eq_zero]
  simp [scalarNonzero]

end Cartan.Proof
