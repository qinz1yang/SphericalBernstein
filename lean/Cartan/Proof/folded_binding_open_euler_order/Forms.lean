import Cartan.Proof.folded_binding_open_euler_order.Basic

noncomputable section

namespace Cartan.BindingOpenEuler

private theorem scalar_contraction {aa ab bb rr rs ss : ℝ}
    (positive : ∀ first second : ℝ, 0 ≤ aa * first^2 + 2*ab*first*second + bb*second^2)
    (negative : ∀ first second : ℝ, rr * first^2 + 2*rs*first*second + ss*second^2 ≤ 0) :
    aa*rr + 2*ab*rs + bb*ss ≤ 0 := by
  have diag : 0 ≤ aa := by simpa using positive 1 0
  have last : 0 ≤ bb := by simpa using positive 0 1
  have low : ss ≤ 0 := by simpa using negative 0 1
  have det : ab^2 ≤ aa*bb := by
    have disc := discrim_le_zero (a := aa) (b := 2*ab) (c := bb) (by
      intro arg
      simpa [sq] using positive arg 1)
    unfold discrim at disc
    nlinarith only [disc]
  rcases diag.eq_or_lt with vanish | strict
  · have mixed : ab = 0 := by
      rw [← vanish, zero_mul] at det
      exact sq_eq_zero_iff.mp (le_antisymm det (sq_nonneg ab))
    rw [← vanish, mixed]
    simpa using mul_nonpos_of_nonneg_of_nonpos last low
  · apply nonpos_of_mul_nonpos_right (a := aa) _ strict
    nlinarith only [negative aa ab, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr det) low]

private theorem plane_split (first second : ℝ) : ((first, second) : Plane) = first • radial + second • angular := by
  ext <;> simp [radial, angular, FoldedContactFrameCalculus.axisVector]

private theorem vertical_split (first second : ℝ) :
    vertical (first, second) = first • vertical radial + second • vertical angular := by
  ext <;> simp [vertical, radial, angular, FoldedContactFrameCalculus.axisVector]

theorem form_contraction (density : Jet →L[ℝ] Jet →L[ℝ] ℝ) (height : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (symDensity : density (vertical angular) (vertical radial) = density (vertical radial) (vertical angular))
    (symHeight : height angular radial = height radial angular)
    (positive : ∀ velocity, 0 ≤ density (vertical velocity) (vertical velocity))
    (negative : ∀ velocity, height velocity velocity ≤ 0) :
    density (vertical (height radial radial, height radial angular)) (vertical radial) +
      density (vertical (height angular radial, height angular angular)) (vertical angular) ≤ 0 := by
  have pos (first second : ℝ) := positive (first, second)
  have neg (first second : ℝ) := negative (first, second)
  simp only [vertical_split, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, symDensity, symHeight] at pos ⊢
  have pn (first second : ℝ) : 0 ≤ density (vertical radial) (vertical radial)*first^2 +
      2*density (vertical radial) (vertical angular)*first*second + density (vertical angular) (vertical angular)*second^2 := by
    nlinarith only [pos first second]
  have nn (first second : ℝ) : height radial radial*first^2 + 2*height radial angular*first*second +
      height angular angular*second^2 ≤ 0 := by
    have low := neg first second
    rw [plane_split first second] at low
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, symHeight] at low
    nlinarith only [low]
  nlinarith only [scalar_contraction pn nn]

end Cartan.BindingOpenEuler
