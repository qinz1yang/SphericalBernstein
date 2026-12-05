import Cartan.Spec.cartan_folded_meridian_pointwise

namespace Cartan.Proof

private theorem meridian_length_lower (point tangent : Vec 3)
    (radialLarge : 1 / 16 < point 0 ^ 2 + point 1 ^ 2)
    (angleLarge : 1 / 2 <
      (point 0 * tangent 1 - point 1 * tangent 0) / (point 0 ^ 2 + point 1 ^ 2) +
        2 * tangent 2) :
    1 / 12 ≤ ‖tangent‖ := by
  let radialSq := point 0 ^ 2 + point 1 ^ 2
  let radius := Real.sqrt radialSq
  let det := point 0 * tangent 1 - point 1 * tangent 0
  have radialPos : 0 < radialSq := by dsimp [radialSq]; linarith only [radialLarge]
  have radiusNonneg : 0 ≤ radius := Real.sqrt_nonneg _
  have radiusSq : radius ^ 2 = radialSq := Real.sq_sqrt radialPos.le
  have radiusLarge : 1 / 4 < radius := by
    apply (sq_lt_sq₀ (by norm_num) radiusNonneg).mp
    rw [radiusSq]
    norm_num at radialLarge ⊢
    exact radialLarge
  have normSq : ‖tangent‖ ^ 2 = tangent 0 ^ 2 + tangent 1 ^ 2 + tangent 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have detSq : det ^ 2 ≤ (radius * ‖tangent‖) ^ 2 := by
    rw [mul_pow, radiusSq, normSq]
    dsimp [det, radialSq]
    nlinarith only [sq_nonneg (point 0 * tangent 0 + point 1 * tangent 1),
      mul_nonneg radialPos.le (sq_nonneg (tangent 2))]
  have detLe : det ≤ radius * ‖tangent‖ :=
    (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      (by simpa only [sq_abs] using detSq))
  have tangentLe : tangent 2 ≤ ‖tangent‖ :=
    (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by
      rw [sq_abs, normSq]
      linarith only [sq_nonneg (tangent 0), sq_nonneg (tangent 1)]))
  have quotientLe : det / radialSq ≤ 4 * ‖tangent‖ := by
    apply (div_le_iff₀ radialPos).mpr
    rw [← radiusSq]
    calc
      det ≤ radius * ‖tangent‖ := detLe
      _ ≤ (4 * radius) * (radius * ‖tangent‖) :=
        le_mul_of_one_le_left (by positivity) (by linarith only [radiusLarge])
      _ = 4 * ‖tangent‖ * radius ^ 2 := by ring
  change 1 / 2 < det / radialSq + 2 * tangent 2 at angleLarge
  linarith only [angleLarge, quotientLe, tangentLe]

theorem cartan_folded_meridian_pointwise : Cartan.Spec.cartan_folded_meridian_pointwise := by
  intro moving param logq label
  dsimp only
  intro sheet conversion
  let measure := measureSlice (angularSlice moving param) param
  let slice := measure logq label
  let speed := Real.sqrt (1 + slice.speed ^ 2)
  rcases sheet with ⟨lengthPos, jacPos, _, radialLarge, angleLarge, _⟩
  rcases conversion with ⟨shapeBound, speedBound, gradientBound, lengthBound, ratioBound, _⟩
  change 0 < slice.length at lengthPos
  change 0 < slice.jac at jacPos
  change (∑ index, slice.curv index ^ 2) < 25 at shapeBound
  change slice.speed ^ 2 ≤ (if param = 3 / 7 then 161 / 256 else 164 / 256) at speedBound
  change (deriv (fun angle => (measure logq angle).speed) label / slice.length) ^ 2 < 4 at gradientBound
  change slice.length ^ 2 < 64 at lengthBound
  change slice.length ^ 2 ≤ 10 * slice.jac * speed at ratioBound
  have lengthLower : 1 / 12 ≤ slice.length :=
    meridian_length_lower slice.point (derivAxis 1 (angularSlice moving param) logq label)
      radialLarge angleLarge
  have lengthUpper : slice.length ≤ 8 :=
    ((sq_lt_sq₀ lengthPos.le (by norm_num : (0 : ℝ) ≤ 8)).mp (by norm_num; exact lengthBound)).le
  have speedSqBound : slice.speed ^ 2 ≤ 164 / 256 := speedBound.trans (by split <;> norm_num)
  have speedUpper : speed < 13 / 10 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    linarith only [speedSqBound]
  have gradientUpper : |deriv (fun angle => (measure logq angle).speed) label / slice.length| < 2 :=
    abs_lt_of_sq_lt_sq (by norm_num; exact gradientBound) (by norm_num)
  have lengthSqLower : (1 / 12 : ℝ) ^ 2 ≤ slice.length ^ 2 :=
    (sq_le_sq₀ (by norm_num) lengthPos.le).mpr lengthLower
  have ratioUpper : 10 * slice.jac * speed < 13 * slice.jac := calc
    _ < 10 * slice.jac * (13 / 10) := mul_lt_mul_of_pos_left speedUpper (by positivity)
    _ = _ := by ring
  have jacLower : 1 / 4096 ≤ slice.jac := by
    linarith only [lengthSqLower, ratioBound, ratioUpper]
  exact ⟨⟨lengthLower, lengthUpper, jacLower⟩, shapeBound, speedUpper, gradientUpper, ratioBound⟩

end Cartan.Proof
