import Cartan.Spec.spectral_two_sided_mass_gap_of_form_comparisons
import Cartan.Proof.spectral_transport_signed_comparisons

namespace Cartan.Proof

open Cartan.Spectral Module Submodule

theorem spectral_two_sided_mass_gap_of_form_comparisons :
    Cartan.Spec.spectral_two_sided_mass_gap_of_form_comparisons := by
  classical
  intro Space _ _ count gradient potential mass form massNonneg formSymm indexCap upperPlane
    diagonal height loadBound loadNonneg loadEstimate
  have lowerCap : IndexAtMost (fun vector => form vector vector -
      (255 / 128) * mass vector vector) count := by
    refine spectralTransport_indexAtMost_of_le (255 / 256) (by norm_num) ?_ indexCap
    intro vector
    linarith only [(abs_le.mp (diagonal vector)).1]
  have upperNeg : HasNegativePlane (fun vector => form vector vector +
      (255 / 128) * mass vector vector) count := by
    refine spectralTransport_hasNegativePlane_of_le (257 / 256) (by norm_num) ?_ upperPlane
    intro vector
    linarith only [(abs_le.mp (diagonal vector)).2, massNonneg vector]
  obtain ⟨plane, planeFinite, planeRank, planeNeg⟩ := upperNeg
  let : FiniteDimensional ℝ plane := planeFinite
  dsimp only at planeNeg
  have planeNonpos (vector : Space) (member : vector ∈ plane) :
      form vector vector + (255 / 128) * mass vector vector ≤ 0 := by
    by_cases vanishes : vector = 0
    · simp [vanishes]
    · exact (planeNeg vector member vanishes).le
  by_contra! violation
  have massStrict : ((128 / 255) * loadBound) ^ 2 < mass height height := by
    rw [← Real.sq_sqrt (massNonneg height)]
    exact (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr violation
  have strictPair (scalar : ℝ) (nonzero : scalar ≠ 0) (test : Space) :
      scalar * form height test < (255 / 256) *
        (scalar ^ 2 * mass height height + mass test test) := by
    calc
      scalar * form height test ≤ |scalar| * (loadBound * Real.sqrt (mass test test)) := by
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (loadEstimate test) (abs_nonneg scalar))
      _ ≤ (255 / 256) * (scalar ^ 2 * ((128 / 255) * loadBound) ^ 2 + mass test test) := by
        have square := sq_nonneg (|scalar| * ((128 / 255) * loadBound) -
          Real.sqrt (mass test test))
        rw [sub_sq, mul_pow, sq_abs, Real.sq_sqrt (massNonneg test)] at square
        linarith only [square]
      _ < (255 / 256) * (scalar ^ 2 * mass height height + mass test test) := by
        have strict := mul_lt_mul_of_pos_left massStrict (sq_pos_of_ne_zero nonzero)
        linarith only [strict]
  have outside : height ∉ plane := by
    intro member
    have bound := strictPair (-1) (by norm_num) height
    linarith only [bound, planeNonpos height member]
  have heightNonzero : height ≠ 0 := by
    rintro rfl
    exact outside plane.zero_mem
  apply lowerCap
  refine ⟨plane ⊔ Submodule.span ℝ {height}, inferInstance, ?_, ?_⟩
  · have dimension := Submodule.finrank_sup_add_finrank_inf_eq plane (Submodule.span ℝ {height})
    rw [(Submodule.disjoint_span_singleton_of_notMem outside).eq_bot, finrank_bot, add_zero,
      planeRank, finrank_span_singleton heightNonzero] at dimension
    exact dimension
  · intro vector member nonzero
    obtain ⟨part, partMem, linePart, lineMem, rfl⟩ := Submodule.mem_sup.mp member
    obtain ⟨scalar, rfl⟩ := Submodule.mem_span_singleton.mp lineMem
    dsimp only
    by_cases scalarZero : scalar = 0
    · subst scalar
      simp only [zero_smul, add_zero] at nonzero ⊢
      linarith only [planeNeg part partMem nonzero, massNonneg part]
    · let test := scalar • height + (2 : ℝ) • part
      have formIdentity : form (part + scalar • height) (part + scalar • height) =
          scalar * form height test + form part part := by
        simp only [test, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, formSymm part height]
        ring
      have massIdentity : mass (part + scalar • height) (part + scalar • height) +
          mass part part = (scalar ^ 2 * mass height height + mass test test) / 2 := by
        simp only [test, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      linarith only [strictPair scalar scalarZero test, planeNonpos part partMem,
        formIdentity, massIdentity]

end Cartan.Proof
