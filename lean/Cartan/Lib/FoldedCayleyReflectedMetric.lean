import Cartan.Lib.FoldedCayleySignedCoordinates
import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedEndpointSignedGraph

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleyReflectedMetric

open BindingCayleyColumns FoldedCayleySignedCoordinates

private def framePerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem skew_reflect (point : Coords 6) :
    skewOf (reflectCoord point) = (skewOf point).submatrix framePerm framePerm := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [skewOf, reflectCoord, coordSign, indexPerm, framePerm, Equiv.swap_apply_def]

private theorem cayley_reflect (point : Coords 6) :
    cayley (skewOf (reflectCoord point)) = (cayley (skewOf point)).submatrix framePerm framePerm := by
  let skew := skewOf point
  have oneFixed := Matrix.submatrix_one_equiv (α := ℝ) framePerm
  have plus : 1 + skew.submatrix framePerm framePerm = (1 + skew).submatrix framePerm framePerm := by
    change _ = (1 : Mat).submatrix framePerm framePerm + skew.submatrix framePerm framePerm
    rw [oneFixed]
  have minus : 1 - skew.submatrix framePerm framePerm = (1 - skew).submatrix framePerm framePerm := by
    change _ = (1 : Mat).submatrix framePerm framePerm - skew.submatrix framePerm framePerm
    rw [oneFixed]
  rw [skew_reflect]
  change (1 + skew.submatrix framePerm framePerm) * (1 - skew.submatrix framePerm framePerm)⁻¹ = _
  rw [plus, minus, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]
  rfl

private theorem diagonal_reflect (ray : Vec 3) :
    diagonalOf (FoldedOrbitGapReflection.mirror ray) = -(diagonalOf ray).submatrix framePerm framePerm := by
  change diagonalOf !₂[ray 0,-ray 1,-ray 2] = _
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [diagonalOf, frameMatrix, framePerm, Equiv.swap_apply_def] <;> ring

private def ambientLinear : Vec 6 →ₗ[ℝ] Vec 6 where
  toFun value := !₂[value 0,-value 1,-value 2,-value 4,-value 3,-value 5]
  map_add' first second := by ext index; fin_cases index <;> simp [add_comm]
  map_smul' scalar value := by ext index; fin_cases index <;> simp

def ambientMotion : Vec 6 ≃L[ℝ] Vec 6 :=
  (LinearEquiv.ofInvolutive ambientLinear (by
    intro value
    ext index
    fin_cases index <;> simp [ambientLinear])).toContinuousLinearEquiv

private theorem ambient_inner (first second : Vec 6) :
    ⟪ambientMotion first, ambientMotion second⟫_ℝ = ⟪first, second⟫_ℝ := by
  change ⟪ambientLinear first, ambientLinear second⟫_ℝ = _
  simp [ambientLinear, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem observe_reflect (matrix : Mat) (last : ℝ) (symm : matrix.IsSymm) :
    observe (-(matrix.submatrix framePerm framePerm), -last) = ambientMotion (observe (matrix,last)) := by
  change _ = ambientLinear (observe (matrix,last))
  ext index
  fin_cases index <;> norm_num [ambientLinear, observe, framePerm, Equiv.swap_apply_def] <;>
    first | ring | rw [symm.apply 0 1]

theorem chart_reflect (moving : MovingData) (rows : Folded.BandRows) (point : Coords 6) :
    let points := Folded.sectionSlice (Folded.roundSection moving rows)
    tubeChart points (reflectCoord point) = ambientMotion (tubeChart points point) := by
  intro points
  let ray := parallelSlice points (point 0) (point 1) (point 2)
  let rotation := cayley (skewOf point)
  have rayEq : parallelSlice points (reflectCoord point 0) (reflectCoord point 1) (reflectCoord point 2) =
      FoldedOrbitGapReflection.mirror ray := by
    simpa [reflectCoord, coordSign, indexPerm, Equiv.swap_apply_def, ray, points] using
      FoldedEndpointSignedGraph.parallel_reflect moving rows (point 0) (point 1) (point 2)
  have symmetric : (rotation * diagonalOf ray * rotationᵀ).IsSymm := by
    have diagSym : (diagonalOf ray).IsSymm := (frame !₂[ray 0,ray 1,0,0,0]).property.1
    change (rotation * diagonalOf ray * rotationᵀ)ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, diagSym.eq, Matrix.mul_assoc]
  rw [chart_observe, chart_observe]
  dsimp only
  rw [rayEq, cayley_reflect, diagonal_reflect]
  change observe (rotation.submatrix framePerm framePerm * -(diagonalOf ray).submatrix framePerm framePerm *
    (rotation.submatrix framePerm framePerm)ᵀ, -ray 2) = _
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.submatrix_mul_equiv]
  change observe (-((rotation * diagonalOf ray).submatrix framePerm framePerm *
    rotationᵀ.submatrix framePerm framePerm), -ray 2) = _
  rw [Matrix.submatrix_mul_equiv]
  exact observe_reflect _ _ symmetric

theorem metric_reflect (moving : MovingData) (rows : Folded.BandRows) (param : ℝ)
    (point : Coords 6) (first second : Fin 6) :
    let metric := tubeMetric (Folded.sectionSlice (Folded.roundSection moving rows)) param
    metric (reflectCoord point) first second = coordSign first * coordSign second *
      metric point (indexPerm first) (indexPerm second) := by
  intro metric
  let points := Folded.sectionSlice (Folded.roundSection moving rows)
  have velocity := coordinateDeriv_reflect (tubeChart points) ambientMotion (chart_reflect moving rows) point
  change ⟪coordinateDeriv (tubeChart points) (reflectCoord point) first,
    coordinateDeriv (tubeChart points) (reflectCoord point) second⟫_ℝ + _ = _ * (⟪_,_⟫_ℝ + _)
  rw [velocity, velocity, real_inner_smul_left, real_inner_smul_right, ambient_inner, mul_add]
  have timeFixed : reflectCoord point 0 = point 0 := by norm_num [reflectCoord, coordSign, indexPerm, Equiv.swap_apply_def]
  have permZero : ∀ axis, indexPerm axis = 0 ↔ axis = 0 := by
    intro axis
    have fixed : indexPerm 0 = 0 := by decide
    rw [← fixed, Equiv.apply_eq_iff_eq, fixed]
  simp only [timeFixed, permZero, ← mul_assoc]
  by_cases zero : first = 0 ∧ second = 0
  · obtain ⟨rfl,rfl⟩ := zero
    simp [coordSign, points]
  · simp [zero, points]

end Cartan.FoldedCayleyReflectedMetric
