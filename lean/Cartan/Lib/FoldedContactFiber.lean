import Cartan.Lib.AngularParallelDeterminant
import Cartan.Lib.CylinderBranchJetBounds
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Filter Topology

namespace Cartan.FoldedContactFiber

def stretch (curvature angle : ℝ) := Real.cos angle - curvature * Real.sin angle

def jacobian (curv : Fin 4 → ℝ) (angle : ℝ) := ∏ index, stretch (curv index) angle

def density (slice : Slice) (speedZ angle radial angular : ℝ) : ℝ :=
  let meridian := stretch (slice.curv 0) angle
  slice.jac * jacobian slice.curv angle * Real.sqrt (1 + (angular / (slice.length * meridian)) ^ 2 +
    (slice.speed + (radial - slice.drift * angular) +
      Real.sin angle * (speedZ * angular / (slice.length ^ 2 * meridian))) ^ 2)

theorem parallel_gap_product {points : Field (Vec 3)} {param logq label : ℝ}
    (nonzero : ∀ index, sliceGap (points logq label) index ≠ 0) (angle : ℝ) :
    (∏ index : Fin 3, sliceGap (parallelSlice points logq label angle) index) =
      (∏ index : Fin 3, sliceGap (points logq label) index) *
      ∏ index : Fin 3, stretch ((measureSlice points param logq label).curv index.succ) angle := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro index _
  simp only [parallelSlice, FoldedOrbitGapForms.gap_add, FoldedOrbitGapForms.gap_smul,
    measureSlice, Fin.cons_succ, stretch]
  field_simp [nonzero index]
  ring

theorem jacobian_jet (curv : Fin 4 → ℝ) (height : ℝ) :
    Variation.Jet (fun amp => jacobian curv (amp * height)) 1 (-(∑ index, curv index) * height)
      (((-(∑ index, curv index)) ^ 2 - (∑ index, curv index ^ 2) - 4) * height ^ 2) := by
  have parallel (angle : ℝ) : Angular.parallelMatrix (Matrix.diagonal curv) angle =
      Matrix.diagonal (fun index => stretch (curv index) angle) := by
    ext row col
    by_cases same : row = col
    · subst col
      simp [Angular.parallelMatrix, stretch, mul_comm]
    · simp [Angular.parallelMatrix, same]
  simpa only [parallel, Matrix.det_diagonal, jacobian, Matrix.trace_diagonal,
    Matrix.diagonal_mul_diagonal, Pi.mul_apply, pow_two, Nat.cast_ofNat] using
    Angular.parallelMatrix_det_jet (Matrix.diagonal curv) height

theorem center_hessian (slice : Slice) (speedZ : ℝ) (velocity : Coords 2) (height : ℝ)
    (regular : slice.length ≠ 0) :
    deriv (deriv (fun amp => density slice speedZ (amp * height)
      (amp * velocity 0) (amp * velocity 1))) 0 =
      CylinderBranchJetBounds.jetDensity slice speedZ 0 velocity height := by
  let factor := fun amp : ℝ => stretch (slice.curv 0) (amp * height)
  let angular := fun amp : ℝ => (velocity 1 / (slice.length * factor amp)) ^ 2
  let mixed := fun amp : ℝ => speedZ * velocity 1 / (slice.length ^ 2 * factor amp)
  let transported := velocity 0 - slice.drift * velocity 1
  have unit : factor 0 = 1 := by simp [factor, stretch]
  have smooth : ContDiffAt ℝ 2 factor 0 := by dsimp [factor, stretch]; fun_prop
  have ha : ContDiffAt ℝ 2 angular 0 :=
    (contDiffAt_const.div (contDiffAt_const.mul smooth) (by simp [unit, regular])).pow 2
  have hm : ContDiffAt ℝ 2 mixed 0 :=
    contDiffAt_const.div (contDiffAt_const.mul smooth) (by simp [unit, regular])
  have result := (Variation.movingAngularScalarHessian slice.jac slice.speed height transported
    (-(∑ index, slice.curv index)) (∑ index, slice.curv index ^ 2) 4 (jacobian_jet _ _) ha hm).deriv
  have eqn : (fun amp => density slice speedZ (amp * height) (amp * velocity 0) (amp * velocity 1)) =
      (fun amp => slice.jac * jacobian slice.curv (amp * height) * Real.sqrt
        (1 + amp ^ 2 * angular amp + (slice.speed + amp * transported +
          amp * Real.sin (amp * height) * mixed amp) ^ 2)) := by
    funext amp
    unfold density
    apply congrArg (fun radicand => slice.jac * jacobian slice.curv (amp * height) * Real.sqrt radicand)
    dsimp only [angular, mixed, transported, factor]
    ring
  rw [eqn, result]
  simp only [CylinderBranchJetBounds.jetDensity, transported, angular, mixed, unit,
    zero_mul, add_zero, div_eq_mul_inv, mul_inv_rev]
  ring

end Cartan.FoldedContactFiber
