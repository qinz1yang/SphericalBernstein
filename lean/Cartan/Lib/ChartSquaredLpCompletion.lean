import Mathlib

noncomputable section

open MeasureTheory Filter Topology

namespace Cartan.ChartSquaredLpCompletion

variable {Domain Target : Type*} [MeasurableSpace Domain] {measure : Measure Domain}
  [NormedAddCommGroup Target] [InnerProductSpace ℝ Target]

theorem dist_sq_toLp {first second : Domain → Target}
    (firstMem : MemLp first 2 measure) (secondMem : MemLp second 2 measure) :
    dist (firstMem.toLp first) (secondMem.toLp second) ^ 2 =
      ∫ point, ‖first point - second point‖ ^ 2 ∂measure := by
  rw [dist_eq_norm, ← firstMem.toLp_sub secondMem, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(firstMem.sub secondMem).coeFn_toLp] with point same
  rw [real_inner_self_eq_norm_sq, same]
  rfl

theorem exists_limit_of_sq_cauchy [CompleteSpace Target] {fields : ℕ → Domain → Target}
    (members : ∀ index, MemLp (fields index) 2 measure)
    (cauchy : ∀ tolerance : ℝ, 0 < tolerance → ∃ start : ℕ,
      ∀ first ≥ start, ∀ second ≥ start,
        (∫ point, ‖fields first point - fields second point‖ ^ 2 ∂measure) < tolerance) :
    ∃ limit : Domain → Target, MemLp limit 2 measure ∧
      Tendsto (fun index => eLpNorm (fields index - limit) 2 measure) atTop (𝓝 0) ∧
      Tendsto (fun index => ∫ point, ‖fields index point - limit point‖ ^ 2 ∂measure)
        atTop (𝓝 0) := by
  let lifted := fun index => (members index).toLp (fields index)
  have liftedCauchy : CauchySeq lifted := by
    apply Metric.cauchySeq_iff.mpr
    intro tolerance positive
    obtain ⟨start, small⟩ := cauchy (tolerance ^ 2) (sq_pos_of_pos positive)
    refine ⟨start, fun first firstLarge second secondLarge => ?_⟩
    apply (sq_lt_sq₀ dist_nonneg positive.le).mp
    exact (dist_sq_toLp (members first) (members second)).trans_lt
      (small first firstLarge second secondLarge)
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete liftedCauchy
  have member := Lp.memLp limit
  have convergesLift : Tendsto lifted atTop (𝓝 (member.toLp (limit : Domain → Target))) := by
    simpa only [Lp.toLp_coeFn] using converges
  refine ⟨limit, member, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fields members limit member).mp
    convergesLift, ?_⟩
  have squares := (tendsto_iff_dist_tendsto_zero.mp convergesLift).pow 2
  simpa only [lifted, dist_sq_toLp, zero_pow (by decide : 2 ≠ 0)] using squares

end Cartan.ChartSquaredLpCompletion
