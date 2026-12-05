import Cartan.Spec.cartan_folded_metric_force_jet

open Matrix
open scoped InnerProductSpace

namespace Cartan.Proof

private theorem folded_metric_pair_sq {size : ℕ} (metric : SqMat size)
    (symmetry : metric.IsSymm) (nonneg : ∀ vec, 0 ≤ quadratic metric vec)
    (first second : Coords size) :
    (first ⬝ᵥ metric *ᵥ second) ^ 2 ≤ quadratic metric first * quadratic metric second := by
  have polynomial (scale : ℝ) : 0 ≤ quadratic metric first * (scale * scale) +
      (2 * (first ⬝ᵥ metric *ᵥ second)) * scale + quadratic metric second := by
    have positive := nonneg (scale • first + second)
    simp only [quadratic, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at positive
    rw [symmetry.dotProduct_mulVec_comm (x := second) (y := first)] at positive
    unfold quadratic
    linarith only [positive]
  have bound := discrim_le_zero polynomial
  unfold discrim at bound
  linarith only [bound]

private theorem folded_source_pair_bound (multiplier radial angular first second energy : ℝ)
    (energy_nonneg : 0 ≤ energy)
    (check : multiplier ^ 2 * (first ^ 2 + second ^ 2) ≤ 8 ^ 2 * energy) :
    |multiplier * (radial * first + angular * second)| ≤
      (8 * Real.sqrt (radial ^ 2 + angular ^ 2)) * Real.sqrt energy := by
  have source_nonneg : 0 ≤ radial ^ 2 + angular ^ 2 := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  calc
    _ = multiplier ^ 2 * (radial * first + angular * second) ^ 2 := by rw [sq_abs, mul_pow]
    _ ≤ multiplier ^ 2 * ((radial ^ 2 + angular ^ 2) * (first ^ 2 + second ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [sq_nonneg (radial * second - angular * first)]
    _ = (radial ^ 2 + angular ^ 2) * (multiplier ^ 2 * (first ^ 2 + second ^ 2)) := by ring
    _ ≤ (radial ^ 2 + angular ^ 2) * (8 ^ 2 * energy) :=
      mul_le_mul_of_nonneg_left check source_nonneg
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt energy_nonneg, Real.sq_sqrt source_nonneg]; ring

private theorem folded_jet_pair (gradient betaGrad test : Coords 6)
    (multiplier sine value radial angular : ℝ) :
    (fun axis => value * gradient axis + multiplier *
      (radial * betaGrad axis + if axis = 1 then angular * sine else 0)) ⬝ᵥ test =
      value * (gradient ⬝ᵥ test) + multiplier * (radial * (betaGrad ⬝ᵥ test) +
        angular * (sine * test 1)) := by
  simp [dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul]

private theorem folded_checked_jet_bound (metric : SqMat 6) (symmetry : metric.IsSymm)
    (gradient betaGrad : Coords 6) (multiplier sine value radial angular : ℝ)
    (grad_bound : quadratic metric⁻¹ gradient ≤ 16 ^ 2)
    (source_bound : ∀ test : Coords 6, multiplier ^ 2 *
      ((betaGrad ⬝ᵥ test) ^ 2 + (sine * test 1) ^ 2) ≤ 8 ^ 2 * quadratic metric test) :
    quadratic metric⁻¹ (fun axis => value * gradient axis + multiplier *
      (radial * betaGrad axis + if axis = 1 then angular * sine else 0)) ≤
        (16 * |value| + 8 * Real.sqrt (radial ^ 2 + angular ^ 2)) ^ 2 := by
  let jet : Coords 6 := fun axis => value * gradient axis + multiplier *
      (radial * betaGrad axis + if axis = 1 then angular * sine else 0)
  let bound := 16 * |value| + 8 * Real.sqrt (radial ^ 2 + angular ^ 2)
  change quadratic metric⁻¹ jet ≤ bound ^ 2
  by_cases invertible : IsUnit metric.det
  · have nonneg (vec : Coords 6) : 0 ≤ quadratic metric vec := by
      have positive : 0 ≤ multiplier ^ 2 * ((betaGrad ⬝ᵥ vec) ^ 2 + (sine * vec 1) ^ 2) := by
        positivity
      linarith only [positive.trans (source_bound vec)]
    have solve (covector : Coords 6) : metric *ᵥ (metric⁻¹ *ᵥ covector) = covector := by
      rw [mulVec_mulVec, mul_nonsing_inv _ invertible, one_mulVec]
    have dual (covector : Coords 6) :
        quadratic metric (metric⁻¹ *ᵥ covector) = quadratic metric⁻¹ covector := by
      unfold quadratic
      rw [solve, dotProduct_comm]
    let test := metric⁻¹ *ᵥ jet
    have cross := folded_metric_pair_sq metric symmetry nonneg test (metric⁻¹ *ᵥ gradient)
    rw [solve gradient, dual gradient, dotProduct_comm test gradient] at cross
    have grad_pair : |gradient ⬝ᵥ test| ≤ 16 * Real.sqrt (quadratic metric test) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, Real.sq_sqrt (nonneg test), mul_comm (16 ^ 2 : ℝ)]
      exact cross.trans (mul_le_mul_of_nonneg_left grad_bound (nonneg test))
    have source_pair := folded_source_pair_bound multiplier radial angular (betaGrad ⬝ᵥ test)
      (sine * test 1) (quadratic metric test) (nonneg test) (source_bound test)
    have pair : jet ⬝ᵥ test ≤ bound * Real.sqrt (quadratic metric test) := calc
      jet ⬝ᵥ test = _ := folded_jet_pair gradient betaGrad test multiplier sine value radial angular
      _ ≤ |value * (gradient ⬝ᵥ test)| +
          |multiplier * (radial * (betaGrad ⬝ᵥ test) + angular * (sine * test 1))| :=
        add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ |value| * (16 * Real.sqrt (quadratic metric test)) +
          (8 * Real.sqrt (radial ^ 2 + angular ^ 2)) * Real.sqrt (quadratic metric test) := by
        rw [abs_mul value]
        exact add_le_add (mul_le_mul_of_nonneg_left grad_pair (abs_nonneg value)) source_pair
      _ = _ := by dsimp only [bound]; ring
    have energy_eq : quadratic metric test = jet ⬝ᵥ test := dual jet
    rw [← energy_eq] at pair
    rw [← dual jet]
    change quadratic metric test ≤ bound ^ 2
    nlinarith only [pair, Real.sq_sqrt (nonneg test),
      sq_nonneg (bound - Real.sqrt (quadratic metric test))]
  · rw [nonsing_inv_apply_not_isUnit _ invertible]
    simpa only [quadratic, zero_mulVec, dotProduct_zero] using (sq_nonneg bound)

theorem cartan_folded_metric_force_jet : Cartan.Spec.cartan_folded_metric_force_jet := by
  intro moving param coord checks prescribed value radial angular
  obtain ⟨positive, magnitude, gradient, source⟩ := checks.2.2.2.2.2 prescribed
  have scalar_ceiling : conversionCeilings param (if prescribed then 3 else 0) = 2 := by
    cases prescribed <;> rfl
  have grad_ceiling : conversionCeilings param (if prescribed then 4 else 1) = 16 := by
    cases prescribed <;> rfl
  have source_ceiling : conversionCeilings param (if prescribed then 5 else 2) = 8 := by
    cases prescribed <;> rfl
  rw [scalar_ceiling] at magnitude
  rw [grad_ceiling] at gradient
  simp only [source_ceiling] at source
  constructor
  · rw [abs_mul, abs_of_pos positive]
    exact mul_le_mul_of_nonneg_right magnitude (abs_nonneg value)
  · apply folded_checked_jet_bound _ _ _ _ _ _ value radial angular gradient source
    apply Matrix.IsSymm.ext
    intro first second
    simp only [tubeMetric, Matrix.of_apply, real_inner_comm, and_comm]

end Cartan.Proof
