import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Lib.PhysicalChamberOrbitSigns

noncomputable section

open Set Filter Topology Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalOffsetOrbitComparison

open PhysicalChamberOrbitChords FoldedOrbitChordTransfer

def chordSquare (first next : Vec 4) (perm : Equiv.Perm (Fin 3)) (flip : Bool) :=
  (∑ row, (Polar.eigenvalues first row - Polar.eigenvalues next (perm row)) ^ 2) +
    (first 2 - (if flip then -next 2 else next 2)) ^ 2 + (first 3 - next 3) ^ 2

theorem chordSquare_id (first next : Vec 4) : chordSquare first next 1 false = dist first next ^ 2 := by
  have identity := (identity_matrix_sq first next).symm.trans (identity_block_dist first next)
  change (∑ row, (Polar.eigenvalues first row - Polar.eigenvalues next row) ^ 2) + _ + _ = _
  rw [identity, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring

theorem placed_comparison {dim : ℕ} {first next normal nextNormal : Vec 4}
    (left right : Rotation) {axis other : Vec dim} (unit : ‖axis‖ = 1) (otherUnit : ‖other‖ = 1)
    (bound : ∀ perm flip, chordSquare normal nextNormal perm flip ≤ 67 ^ 2 * chordSquare first next perm flip) :
    dist (placed left axis normal) (placed right other nextNormal) ≤
      67 * dist (placed left axis first) (placed right other next) := by
  obtain ⟨weight, nonnegative, total, formula⟩ := FoldedSpectralChord.orbit_chord_weights left right
  let cosine := inner ℝ axis other
  let plus := (1 + cosine) / 2
  let minus := (1 - cosine) / 2
  have ab : |cosine| ≤ 1 := by simpa [cosine, unit, otherUnit] using abs_real_inner_le_norm axis other
  have plusPos : 0 ≤ plus := by dsimp [plus]; linarith [(abs_le.mp ab).1]
  have minusPos : 0 ≤ minus := by dsimp [minus]; linarith [(abs_le.mp ab).2]
  let average (coord target : Vec 4) (flip : Bool) := ∑ perm, weight perm * chordSquare coord target perm flip
  have avg (coord target : Vec 4) (flip : Bool) : average coord target flip =
      ‖block left coord - block right target‖ ^ 2 +
      (coord 2 - (if flip then -target 2 else target 2)) ^ 2 + (coord 3 - target 3) ^ 2 := by
    change _ = ‖(block left coord).val - (block right target).val‖ ^ 2 + _ + _
    rw [matrix_eq, matrix_eq, formula]
    simp [average, chordSquare, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total]
  have mix (coord target : Vec 4) : dist (placed left axis coord) (placed right other target) ^ 2 =
      plus * average coord target false + minus * average coord target true := by
    rw [avg, avg, placed_dist_sq, norm_sub_sq_real]
    simp only [Bool.false_eq_true, ↓reduceIte, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, unit, otherUnit, mul_one, sq_abs, plus, minus, cosine]
    ring
  have avgLe (flip : Bool) : average normal nextNormal flip ≤ 67 ^ 2 * average first next flip := by
    rw [show 67 ^ 2 * average first next flip = ∑ perm, weight perm * (67 ^ 2 * chordSquare first next perm flip) by
      simp [average, Finset.mul_sum, mul_left_comm]]
    exact Finset.sum_le_sum fun perm _ => mul_le_mul_of_nonneg_left (bound perm flip) (nonnegative perm)
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, mix, mix]
  nlinarith only [mul_le_mul_of_nonneg_left (avgLe false) plusPos,
    mul_le_mul_of_nonneg_left (avgLe true) minusPos]

private theorem continuous_chordSquare (first : Vec 4) (perm : Equiv.Perm (Fin 3)) (flip : Bool) :
    Continuous (fun next => chordSquare first next perm flip) := by
  cases flip <;> unfold chordSquare Polar.eigenvalues <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_three]
  all_goals
    have each (idx : Fin 3) : Continuous (fun coord : Vec 4 => Polar.eigenvalues coord idx) := by
      fin_cases idx <;> simp [Polar.eigenvalues] <;> fun_prop
    change Continuous (fun next : Vec 4 => (_ - Polar.eigenvalues next _) ^ 2 +
      (_ - Polar.eigenvalues next _) ^ 2 + (_ - Polar.eigenvalues next _) ^ 2 + _ + _)
    fun_prop (disch := assumption)

theorem eventual_comparison {points normals : ℝ × ℝ → Vec 4} {site : ℝ × ℝ}
    (posCont : ContinuousAt points site) (norCont : ContinuousAt normals site)
    (simple : Function.Injective (Polar.eigenvalues (points site))) (axial : points site 2 ≠ 0)
    (gap : ∀ row col, |Polar.eigenvalues (normals site) row - Polar.eigenvalues (normals site) col| ≤
      (133/2) * |Polar.eigenvalues (points site) row - Polar.eigenvalues (points site) col|)
    (axialBound : |normals site 2| ≤ (133/2) * |points site 2|)
    (meridian : ∀ᶠ next in 𝓝 site, dist (normals next) (normals site) ≤ 67 * dist (points next) (points site)) :
    ∀ᶠ next in 𝓝 site, ∀ perm flip,
      chordSquare (normals site) (normals next) perm flip ≤ 67^2 * chordSquare (points site) (points next) perm flip := by
  classical
  apply Filter.eventually_all.mpr
  intro perm
  apply Filter.eventually_all.mpr
  intro flip
  by_cases same : perm = 1 ∧ flip = false
  · obtain ⟨rfl, rfl⟩ := same
    filter_upwards [meridian] with next bound
    simp only [chordSquare_id, ← mul_pow]
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mpr
    simpa only [dist_comm] using bound
  have gapSq (row : Fin 3) := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num : 0 ≤ (133/2 : ℝ)) (abs_nonneg _))).mpr (gap row (perm row))
  simp only [mul_pow, sq_abs] at gapSq
  have sumLe := Finset.sum_le_sum (s := Finset.univ) (fun row _ => gapSq row)
  rw [← Finset.mul_sum] at sumLe
  have axialSq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num : 0 ≤ (133/2 : ℝ)) (abs_nonneg _))).mpr axialBound
  simp only [mul_pow, sq_abs] at axialSq
  have weak : chordSquare (normals site) (normals site) perm flip ≤
      (133/2)^2 * chordSquare (points site) (points site) perm flip := by
    cases flip <;> simp [chordSquare] <;> linarith only [sumLe, axialSq]
  have positive : 0 < chordSquare (points site) (points site) perm flip := by
    have sumN := Finset.sum_nonneg (s := Finset.univ) (fun row _ =>
      sq_nonneg (Polar.eigenvalues (points site) row - Polar.eigenvalues (points site) (perm row)))
    cases flip
    · have moved : ∃ row, row ≠ perm row := by
        by_contra! fix
        apply same
        exact ⟨Equiv.ext fun row => (fix row).symm, rfl⟩
      obtain ⟨row, moved⟩ := moved
      have strict := sq_pos_of_ne_zero (sub_ne_zero.mpr (simple.ne moved))
      have single := Finset.single_le_sum (s := Finset.univ) (f := fun idx =>
        (Polar.eigenvalues (points site) idx - Polar.eigenvalues (points site) (perm idx)) ^ 2)
        (fun idx _ => sq_nonneg _) (Finset.mem_univ row)
      simpa [chordSquare] using strict.trans_le single
    · simp only [chordSquare, ↓reduceIte, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
      nlinarith only [sumN, sq_pos_of_ne_zero axial]
  have strict : chordSquare (normals site) (normals site) perm flip <
      67^2 * chordSquare (points site) (points site) perm flip :=
    weak.trans_lt (mul_lt_mul_of_pos_right (by norm_num) positive)
  exact (((continuous_chordSquare _ perm flip).continuousAt.comp norCont).eventually_lt
    (continuousAt_const.mul ((continuous_chordSquare _ perm flip).continuousAt.comp posCont)) strict).mono
      (fun _ h => h.le)

end Cartan.PhysicalOffsetOrbitComparison
