import Cartan.Spec.folded_parallel_ratio_product_derivative_bound

open scoped BigOperators

namespace Cartan.Proof

theorem folded_parallel_ratio_product_derivative_bound :
    Cartan.Spec.folded_parallel_ratio_product_derivative_bound := by
  intro curvature site bound bound_nonneg jets axis
  classical
  let line := Function.update site axis
  let height (arg : ℝ) := line arg 2
  let speed : ℝ := if axis = 2 then 1 else 0
  let factor (index : Fin 4) (arg : ℝ) :=
    Real.cos (height arg) - curvature index (line arg) * Real.sin (height arg)
  have line_at : line (site axis) = site := Function.update_eq_self axis site
  have height_at : height (site axis) = site 2 := congrFun line_at 2
  have height_deriv : HasDerivAt height speed (site axis) := by
    by_cases axis_eq : axis = 2
    · subst axis
      simpa [height, line, speed] using (hasDerivAt_id' (site 2))
    · simpa [height, line, speed, axis_eq, Ne.symm axis_eq] using
        (hasDerivAt_const (site axis) (site 2))
  have speed_bound : |speed| ≤ 1 := by
    by_cases axis_eq : axis = 2 <;> simp [speed, axis_eq]
  have field_deriv (index : Fin 4) :
      HasDerivAt (fun arg => curvature index (line arg))
        (coordinateDeriv (curvature index) site axis) (site axis) := by
    have field_diff := (jets index).1
    rw [← line_at] at field_diff
    exact (field_diff.comp (site axis) (hasDerivAt_update site axis (site axis)).differentiableAt).hasDerivAt
  let slope (index : Fin 4) :=
    -Real.sin (site 2) * speed -
      (coordinateDeriv (curvature index) site axis * Real.sin (site 2) +
        curvature index site * (Real.cos (site 2) * speed))
  have factor_deriv (index : Fin 4) : HasDerivAt (factor index) (slope index) (site axis) := by
    simpa only [factor, slope, line_at, height_at, add_comm] using
      (height_deriv.cos.fun_sub ((field_deriv index).fun_mul height_deriv.sin))
  have sin_bound := Real.abs_sin_le_one (site 2)
  have cos_bound := Real.abs_cos_le_one (site 2)
  have factor_bound (index : Fin 4) : |factor index (site axis)| ≤ 1 + bound := by
    simp only [factor, line_at, height_at]
    calc
      _ ≤ |Real.cos (site 2)| + |curvature index site * Real.sin (site 2)| := abs_sub _ _
      _ ≤ 1 + bound := by
        rw [abs_mul]
        exact add_le_add cos_bound (by
          simpa using mul_le_mul (jets index).2.1 sin_bound (abs_nonneg _) bound_nonneg)
  have slope_bound (index : Fin 4) : |slope index| ≤ 1 + 2 * bound := by
    have cos_speed : |Real.cos (site 2) * speed| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul cos_bound speed_bound (abs_nonneg _) zero_le_one
    have sin_speed : |-Real.sin (site 2) * speed| ≤ 1 := by
      rw [abs_mul, abs_neg]
      simpa using mul_le_mul sin_bound speed_bound (abs_nonneg _) zero_le_one
    have field_sin : |coordinateDeriv (curvature index) site axis * Real.sin (site 2)| ≤ bound := by
      rw [abs_mul]
      simpa using mul_le_mul ((jets index).2.2 axis) sin_bound (abs_nonneg _) bound_nonneg
    have field_cos : |curvature index site * (Real.cos (site 2) * speed)| ≤ bound := by
      rw [abs_mul]
      simpa using mul_le_mul (jets index).2.1 cos_speed (abs_nonneg _) bound_nonneg
    dsimp only [slope]
    refine (abs_sub _ _).trans ?_
    exact (add_le_add sin_speed ((abs_add_le _ _).trans (add_le_add field_sin field_cos))).trans
      (by ring_nf; rfl)
  have product_deriv := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun index _ => factor_deriv index)
  change |deriv (fun arg => ∏ index, factor index arg) (site axis)| ≤ _
  rw [product_deriv.deriv]
  simp only [smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _index : Fin 4, (1 + bound) ^ 3 * (1 + 2 * bound) := by
      apply Finset.sum_le_sum
      intro index _
      rw [abs_mul, Finset.abs_prod]
      have remaining_bound :
          ∏ other ∈ (Finset.univ : Finset (Fin 4)).erase index, |factor other (site axis)| ≤
            (1 + bound) ^ 3 := by
        calc
          _ ≤ ∏ _other ∈ (Finset.univ : Finset (Fin 4)).erase index, (1 + bound) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun other _ => factor_bound other)
          _ = _ := by simp [Finset.card_erase_of_mem, Finset.mem_univ]
      exact mul_le_mul remaining_bound (slope_bound index) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

end Cartan.Proof
