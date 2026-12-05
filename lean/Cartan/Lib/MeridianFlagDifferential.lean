import Cartan.Lib.MeridianAngularFiber

noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.MeridianFlagDifferential

open FoldedBindingMatrix MeridianAngularFiber PhysicalFoldedBlockTests

local notation "quadratic" => FoldedBindingMatrix.quadratic

def rate (velocity : Vec 5) : Vec 5 :=
  !₂[2 * velocity 1, 2 * velocity 0, 0, √3 * velocity 3, -√3 * velocity 4]

set_option maxHeartbeats 2600000 in
theorem quadratic_cross (velocity : Vec 5) (time : ℝ) :
    quadratic (diagonal 1 0 + time • velocity) =
      quadratic (diagonal 1 0) + time • rate velocity + time ^ 2 • quadratic velocity := by
  have radical : √(6 : ℝ) = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have fourth : √(2 : ℝ) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; norm_num
  have thirdFourth : √(3 : ℝ) ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; norm_num
  have coordinates (vec : Vec 5) : quadratic vec = frameCoords (√6 • (frameMatrix vec * frameMatrix vec -
      ((frameMatrix vec * frameMatrix vec).trace / 3) • 1)) := rfl
  simp only [coordinates]
  ext index
  fin_cases index <;> norm_num [rate, frameCoords, frameMatrix, FoldedBindingMatrix.diagonal, Matrix.mul_apply, Matrix.trace,
    Fin.sum_univ_three, radical] <;> ring_nf <;> norm_num [fourth, thirdFourth, FoldedBindingMatrix.diagonal] <;> ring

theorem quadratic_rate (velocity : Vec 5) : fderiv ℝ quadratic (diagonal 1 0) velocity = rate velocity := by
  let curve := fun time : ℝ => diagonal 1 0 + time • velocity
  have linear : HasDerivAt curve velocity 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const velocity).const_add (diagonal 1 0))
  have actual := (quadratic_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 linear
  have middle := ((hasDerivAt_id (0 : ℝ)).smul_const (rate velocity)).const_add (quadratic (diagonal 1 0))
  have last := (hasDerivAt_pow 2 (0 : ℝ)).smul_const (quadratic velocity)
  have eqn : quadratic ∘ curve = fun time : ℝ =>
      quadratic (diagonal 1 0) + time • rate velocity + time ^ 2 • quadratic velocity := funext (quadratic_cross velocity)
  rw [eqn] at actual
  simpa [curve] using actual.unique (middle.add last)

theorem quadratic_rotated_rate (rot : Rotation) (velocity : Vec 5) :
    fderiv ℝ quadratic (plane rot (1, 0)) (action rot velocity) = action rot (rate velocity) := by
  let base := diagonal 1 0
  let motion := (action rot).toContinuousLinearMap
  have ldiff := (quadratic_smooth.differentiable (by simp) (motion base)).hasFDerivAt.comp base motion.hasFDerivAt
  have rdiff := motion.hasFDerivAt.comp base (quadratic_smooth.differentiable (by simp) base).hasFDerivAt
  have agree : quadratic ∘ motion = motion ∘ quadratic := funext (quadratic_action rot)
  rw [agree] at ldiff
  have applyEq := congrArg (fun op : Vec 5 →L[ℝ] Vec 5 => op velocity) (ldiff.unique rdiff)
  change fderiv ℝ quadratic (plane rot (1, 0)) (action rot velocity) = action rot (fderiv ℝ quadratic base velocity) at applyEq
  simpa [base, quadratic_rate] using applyEq

theorem invariants_rate (rot : Rotation) (velocity : Vec 5) :
    fderiv ℝ invariants (plane rot (1, 0)) (action rot velocity) = (2 * velocity 0, 3 * velocity 1) := by
  let base := plane rot (1, 0)
  have length := (hasFDerivAt_id base).inner ℝ (hasFDerivAt_id base)
  have cube := (hasFDerivAt_id base).inner ℝ (quadratic_smooth.differentiable (by simp) base).hasFDerivAt
  have congr : invariants = fun vec => (⟪vec, vec⟫_ℝ, ⟪vec, quadratic vec⟫_ℝ) := by
    funext vec; simp [invariants, cubic]
  change fderiv ℝ invariants base _ = _
  rw [congr]
  rw [show fderiv ℝ (fun vec : Vec 5 => (⟪vec, vec⟫_ℝ, ⟪vec, quadratic vec⟫_ℝ)) base = _ from (length.prodMk cube).fderiv]
  change (⟪base, action rot velocity⟫_ℝ + ⟪action rot velocity, base⟫_ℝ,
    ⟪base, fderiv ℝ quadratic base (action rot velocity)⟫_ℝ + ⟪action rot velocity, quadratic base⟫_ℝ) = _
  rw [show base = plane rot (1, 0) from rfl, quadratic_rotated_rate, quadratic_plane]
  change (⟪action rot _, action rot _⟫_ℝ + ⟪action rot _, action rot _⟫_ℝ,
    ⟪action rot _, action rot _⟫_ℝ + ⟪action rot _, action rot _⟫_ℝ) = _
  simp only [(action rot).inner_map_map]
  apply Prod.ext <;> simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five,
    FoldedBindingMatrix.diagonal, rate] <;> ring

end Cartan.MeridianFlagDifferential
