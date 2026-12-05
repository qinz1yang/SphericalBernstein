import Cartan.Lib.SlabChristoffelGramRestriction
import Cartan.Lib.FoldedInvariantTubeJetMetric
import Cartan.Lib.FoldedSharpDistanceCharts

noncomputable section

open Matrix Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.CayleyMeridianHessianReadout

open BindingCayleyColumns SlabChristoffelGramRestriction FoldedInvariantTubeJetMetric

def block (matrix : SqMat 6) : SqMat 3 := matrix.submatrix active active

def reading (matrix : SqMat 6) (jet : Fin 6 → SqMat 6) (row col : Fin 6) : ℝ :=
  -(∑ idx : Fin 3, (block matrix)⁻¹ 2 idx *
    (jet row (active idx) col + jet col (active idx) row - jet (active idx) row col)) / 2

theorem reading_continuous {Space : Type*} [TopologicalSpace Space] {site : Space}
    {matrix : Space → SqMat 6} {jet : Space → Fin 6 → SqMat 6}
    (hm : ContinuousAt matrix site) (hj : ContinuousAt jet site)
    (unit : IsUnit (block (matrix site)).det) (row col : Fin 6) :
    ContinuousAt (fun pos => reading (matrix pos) (jet pos) row col) site := by
  have hb : ContinuousAt (fun pos => block (matrix pos)) site := continuousAt_pi.mpr fun idx =>
    continuousAt_pi.mpr fun jdx => continuousAt_pi.mp (continuousAt_pi.mp hm (active idx)) (active jdx)
  have hi := (continuousAt_matrix_inv (block (matrix site)) (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp unit))).comp (f := fun pos => block (matrix pos)) hb
  have inn (idx : Fin 3) : ContinuousAt (fun pos => (block (matrix pos))⁻¹ 2 idx) site :=
    continuousAt_pi.mp (continuousAt_pi.mp hi 2) idx
  have elem (idx jdx kdx : Fin 6) : ContinuousAt (fun pos => jet pos idx jdx kdx) site :=
    continuousAt_pi.mp (continuousAt_pi.mp (continuousAt_pi.mp hj idx) jdx) kdx
  unfold reading
  simp only [Fin.sum_univ_three]
  fun_prop (disch := assumption)

theorem reading_eq {metric : Coords 6 → SqMat 6} {pos : Coords 6}
    (unit : IsUnit (metric pos).det) (unitBlock : IsUnit (block (metric pos)).det)
    (cross : ∀ row col : Fin 3, metric pos (active row) (col.natAdd 3) = 0) (row col : Fin 6) :
    reading (metric pos) (coordinateDeriv metric pos) row col =
      FoldedSharpDistanceCharts.heightHessian metric pos row col := by
  let smaller := block (metric pos)
  have pairing (idx : Fin 6) : (∑ lower, smaller⁻¹ 2 lower * metric pos (active lower) idx) =
      (Pi.single 2 1 : Coords 6) idx := by
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ idx
    · intro kdx
      have one := congrFun (congrFun (smaller.nonsing_inv_mul unitBlock) 2) kdx
      change (∑ lower, smaller⁻¹ 2 lower * smaller lower kdx) = _
      rw [← Matrix.mul_apply, one]
      fin_cases kdx <;> rfl
    · intro kdx
      simp only [cross, mul_zero, Finset.sum_const_zero]
      fin_cases kdx <;> rfl
  have rowEq := inverse_row_of_dual unit pairing
  change _ = -christoffel metric pos 2 row col
  unfold christoffel
  simp_rw [show ∀ idx, (metric pos)⁻¹ 2 idx = BindingMeridianBlockAlgebra.extend (smaller⁻¹ 2) idx from congrFun rowEq]
  rw [sum_extended]
  exact neg_div _ _

theorem metric_blocks {points : Field (Vec 3)} {param : ℝ} {pos : Triple}
    {cols : Fin 3 → Vec 3} (columns : ∀ idx : Fin 3,
      coordinateDeriv (tubeChart points) (full pos) (active idx) = insertMeridian (cols idx)) :
    block (tubeMetric points param (full pos)) = gramBlock (timeRate param (pos 0)) cols ∧
    ∀ row col : Fin 3, tubeMetric points param (full pos) (active row) (col.natAdd 3) = 0 := by
  constructor
  · ext row col
    simp only [block, submatrix_apply, tubeMetric, of_apply, columns, inner_insert, gramBlock]
    fin_cases row <;> fin_cases col <;> rfl
  · intro row col
    simp only [tubeMetric, of_apply, columns]
    rw [real_inner_comm, full, orbit_orthogonal]
    fin_cases col <;> simp [Fin.natAdd]

end Cartan.CayleyMeridianHessianReadout
