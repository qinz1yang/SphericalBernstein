import Cartan.Spec.cartan_moving_forcing_physical_trace_gradient

namespace Cartan.Proof

theorem cartan_moving_forcing_physical_trace_gradient :
    Cartan.Spec.cartan_moving_forcing_physical_trace_gradient := by
  intro moving _ _ _ physical _ _ _ param paramMem
  have physicalIndex : ∃ index : Fin 4, param = 3 / (7 + 2 * (index.val : ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at paramMem
    rcases paramMem with rfl | rfl | rfl
    · refine ⟨0, ?_⟩
      change (3 : ℝ) / 7 = 3 / (7 + 2 * ((0 : ℕ) : ℝ))
      norm_num
    · refine ⟨1, ?_⟩
      change (1 : ℝ) / 3 = 3 / (7 + 2 * ((1 : ℕ) : ℝ))
      norm_num
    · refine ⟨2, ?_⟩
      change (3 : ℝ) / 11 = 3 / (7 + 2 * ((2 : ℕ) : ℝ))
      norm_num
  obtain ⟨index, rfl⟩ := physicalIndex
  let scalar : ℝ := ((74143844455609780842539459558340119691847141978678313241475 : ℕ) : ℝ) / 2 ^ 240
  let gradient : ℝ := ((3302229419737044659327685307400977333525035952000956968193812392716 : ℕ) : ℝ) / 2 ^ 240
  have scalarNonneg : 0 ≤ scalar := by norm_num [scalar]
  have gradientNonneg : 0 ≤ gradient := by norm_num [gradient]
  refine ⟨scalar, gradient, scalarNonneg, gradientNonneg, ?_, ?_, ?_⟩
  · norm_num [scalar]
  · norm_num [scalar, gradient]
  · intro radial angularSq square
    have certified := (physical index).2 radial angularSq square
    let value := strippedTrace moving (3 / (7 + 2 * (index.val : ℝ))) radial angularSq
    have traceSq : radial * angularSq * value ^ 2 ≤ scalar ^ 2 := certified.1
    have gradientSq : ‖traceGrad (strippedTrace moving (3 / (7 + 2 * (index.val : ℝ))))
        radial angularSq‖ ^ 2 ≤ gradient ^ 2 := certified.2.2
    have productNonneg : 0 ≤ radial * angularSq := mul_nonneg square.1.1.le square.2.1.le
    constructor
    · change |√(radial * angularSq) * value| ≤ scalar
      apply (sq_le_sq₀ (abs_nonneg _) scalarNonneg).mp
      rwa [sq_abs, mul_pow, Real.sq_sqrt productNonneg]
    · exact (sq_le_sq₀ (norm_nonneg _) gradientNonneg).mp gradientSq

end Cartan.Proof
