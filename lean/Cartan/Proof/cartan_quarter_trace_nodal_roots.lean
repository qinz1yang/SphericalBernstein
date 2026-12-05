import Cartan.Spec.cartan_quarter_trace_nodal_roots

namespace Cartan.Proof

theorem cartan_quarter_trace_nodal_roots : Cartan.Spec.cartan_quarter_trace_nodal_roots := by
  intro moving nodes index radial angularSq interior
  let sample := QuarterFrozenTrace.node index
  let value := strippedTrace moving sample radial angularSq
  have productNonneg : 0 ≤ radial * angularSq :=
    mul_nonneg interior.1.1.le interior.2.1.le
  obtain ⟨compactBound, strippedBound, gradientBound⟩ := (nodes index).2 radial angularSq interior
  refine ⟨(sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_,
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  · calc
      |Real.sqrt (radial * angularSq) * value| ^ 2 = radial * angularSq * value ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt productNonneg]
      _ ≤ ((195000367206876702273885970324699744665792551562282086460397 : ℝ) /
          2 ^ 240) ^ 2 := compactBound
      _ ≤ (1 / 2 ^ 43 : ℝ) ^ 2 := by norm_num
  · calc
      |value| ^ 2 = value ^ 2 := sq_abs value
      _ ≤ ((222104621517758639394316740519254792813046003163731386790355702 : ℝ) /
          2 ^ 240) ^ 2 := strippedBound
      _ ≤ (1 / 2 ^ 32 : ℝ) ^ 2 := by norm_num
  · calc
      ‖traceGrad (strippedTrace moving sample) radial angularSq‖ ^ 2 ≤
          ((8684954961605410756759577982118817366133390192485394968055385304938 : ℝ) /
            2 ^ 240) ^ 2 := gradientBound
      _ ≤ (1 / 2 ^ 17 : ℝ) ^ 2 := by norm_num

end Cartan.Proof
