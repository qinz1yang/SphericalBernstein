import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

namespace Cartan.FoldedParallelWallReflection

open FoldedSquareTube

private def mirrorLinear (wall : ℝ) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun point := !₂[Real.cos (2 * wall) * point 0 + Real.sin (2 * wall) * point 1,
    Real.sin (2 * wall) * point 0 - Real.cos (2 * wall) * point 1, point 2]
  map_add' first second := by ext index; fin_cases index <;> simp <;> ring
  map_smul' scalar point := by ext index; fin_cases index <;> simp <;> ring

def mirror (wall : ℝ) := (mirrorLinear wall).toContinuousLinearMap

theorem mirror_norm (wall : ℝ) (point : Vec 3) : ‖mirror wall point‖ = ‖point‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mirror, mirrorLinear]
  linear_combination (point 0 ^ 2 + point 1 ^ 2) * Real.sin_sq_add_cos_sq (2 * wall)

theorem direction_mirror (wall : ℝ) (point : Vec 3) :
    direction (mirror wall point) = mirror wall (direction point) := by
  simp [direction, mirror_norm]

private theorem cross_mirror (wall : ℝ) (point tangent : Vec 3) :
    crossVec (mirror wall point) (-(mirror wall tangent)) = mirror wall (crossVec point tangent) := by
  ext index
  fin_cases index
  · simp [crossVec, cross_apply, mirror, mirrorLinear]; ring
  · simp [crossVec, cross_apply, mirror, mirrorLinear]; ring
  · simp [crossVec, cross_apply, mirror, mirrorLinear]
    linear_combination (point 0 * tangent 1 - point 1 * tangent 0) * Real.sin_sq_add_cos_sq (2 * wall)

theorem parallel_fixed {points : Field (Vec 3)} {square wall : ℝ}
    (reflect : ∀ label, points square (2 * wall - label) = mirror wall (points square label)) (height : ℝ) :
    mirror wall (parallelSlice points square wall height) = parallelSlice points square wall height := by
  have center : 2 * wall - wall = wall := by ring
  have fixed : mirror wall (points square wall) = points square wall := by
    simpa only [center] using (reflect wall).symm
  have tangent : -(mirror wall (deriv (points square) wall)) = deriv (points square) wall := by
    by_cases diff : DifferentiableAt ℝ (points square) wall
    · have same : (fun label => points square (2 * wall - label)) = mirror wall ∘ points square := funext reflect
      have rate := ((mirror wall).hasFDerivAt.comp_hasDerivAt wall diff.hasDerivAt).deriv
      rw [← same, deriv_comp_const_sub, center] at rate
      rw [← rate, neg_neg]
    · simp [deriv_zero_of_not_differentiableAt diff]
  have cross := cross_mirror wall (points square wall) (deriv (points square) wall)
  rw [fixed, tangent] at cross
  have normal : mirror wall (sliceNormal points square wall) = sliceNormal points square wall := by
    change mirror wall (direction (crossVec (points square wall) (deriv (points square) wall))) =
      direction (crossVec (points square wall) (deriv (points square) wall))
    rw [← direction_mirror, ← cross]
  simp only [parallelSlice, map_add, map_smul, fixed, normal]

theorem gap_fixed {wall : ℝ} {point : Vec 3} (fixed : mirror wall point = point) (index : Fin 3)
    (zero : sourceGap wall index = 0) : sliceGap point index = 0 := by
  have first : Real.cos (2 * wall) * point 0 + Real.sin (2 * wall) * point 1 = point 0 :=
    congrArg (fun vector : Vec 3 => vector 0) fixed
  have second : Real.sin (2 * wall) * point 0 - Real.cos (2 * wall) * point 1 = point 1 :=
    congrArg (fun vector : Vec 3 => vector 1) fixed
  rw [Real.cos_two_mul, Real.sin_two_mul] at first second
  let along := Real.cos wall * point 0 + Real.sin wall * point 1
  have horizontal₀ : point 0 = along * Real.cos wall := by
    dsimp [along]
    linear_combination -(1 / 2 : ℝ) * first
  have horizontal₁ : point 1 = along * Real.sin wall := by
    dsimp [along]
    linear_combination -(1 / 2 : ℝ) * second - point 1 * Real.sin_sq_add_cos_sq wall
  calc
    sliceGap point index = along * sourceGap wall index := by
      fin_cases index <;> simp [sliceGap, sourceGap, gap, horizontal₀, horizontal₁] <;> ring
    _ = 0 := by rw [zero, mul_zero]

end Cartan.FoldedParallelWallReflection
