import Cartan.Lib.CellObservableJets

noncomputable section

open Matrix Set

namespace Cartan.CylinderObservableInverse

open BoundedCellAverages CellObservableJets CellSchurMoments

private theorem inverse_cont {cell : Cell .cylinder} {field : Field Form} {bounds : LocalBounds}
    (regular : regularCoefficients field) (valid : bounds.valid cell field) (row col : Fin 2) :
    ContinuousOn (fun point : ℝ × ℝ => (field point.1 point.2).principal⁻¹ row col) domain := by
  intro point member
  let matrix := fun point : ℝ × ℝ => (field point.1 point.2).principal
  have hc : ContinuousWithinAt matrix domain point :=
    continuousWithinAt_pi.mpr fun first => continuousWithinAt_pi.mpr fun second => (regular.1 first second).1 point member
  have inv := continuousAt_matrix_inv (matrix point)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (valid.1 _ _ member).1.det_pos.ne')
  exact (continuous_apply_apply row col).continuousAt.comp_continuousWithinAt (inv.comp_continuousWithinAt hc)

private def dualObs {cell : Cell .cylinder} {field : Field Form} {bounds : LocalBounds}
    (regular : regularCoefficients field) (valid : bounds.valid cell field) (vector : Coords 2) : Observable := by
  let diag := fun axis : Fin 2 => if axis = 1 ∧ cell.col.val + 1 = Mesh.cylinder.cols then (3/16 : ℝ) else 1/8
  refine ⟨fun point => quadratic (field point.1 point.2).principal⁻¹ vector, ?_,
    bounds.variance * ∑ axis, vector axis ^ 2 / diag axis, ?_⟩
  · simp only [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have ccont := inverse_cont regular valid
    exact (continuousOn_const.mul (((ccont 0 0).mul continuousOn_const).add
      ((ccont 0 1).mul continuousOn_const))).add (continuousOn_const.mul
      (((ccont 1 0).mul continuousOn_const).add ((ccont 1 1).mul continuousOn_const)))
  · intro point hp
    have cond := valid.1 _ _ hp
    rw [abs_of_nonneg (by simpa only [quadratic, star_trivial] using cond.1.inv.posSemidef.dotProduct_mulVec_nonneg vector)]
    simpa only [ne_eq, not_true_eq_false, ↓reduceIte, diag] using cond.2.2.2 vector

def inverseEntry {cell : Cell .cylinder} {field : Field Form} {bounds : LocalBounds}
    (regular : regularCoefficients field) (valid : bounds.valid cell field) (row col : Fin 2) : Observable := by
  let unit : Fin 2 → Coords 2 := fun axis => Pi.single axis 1
  let represented := constant (1/2) * (dualObs regular valid (unit row + unit col) -
    dualObs regular valid (unit row) - dualObs regular valid (unit col))
  refine ⟨fun point => (field point.1 point.2).principal⁻¹ row col, inverse_cont regular valid row col, ?_⟩
  obtain ⟨bound, hb⟩ := represented.property.2
  refine ⟨bound, fun point member => ?_⟩
  suffices h : represented.val point = (field point.1 point.2).principal⁻¹ row col by
    simpa only [h] using hb point member
  have symmetry := (valid.1 _ _ member).1.inv.isHermitian.isSymm.apply col row
  change (1/2 : ℝ) * (quadratic (field point.1 point.2).principal⁻¹ (unit row + unit col) -
    quadratic (field point.1 point.2).principal⁻¹ (unit row) - quadratic (field point.1 point.2).principal⁻¹ (unit col)) = _
  simp only [quadratic, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  simp [unit, Matrix.mulVec_single_one, single_dotProduct, symmetry]
  ring

def shape (cell : Cell .cylinder) (side : Fin 4) : Observable :=
  ofContinuous (cell.shape side).uncurry (by
    change Continuous (fun point : ℝ × ℝ => cell.shape side point.1 point.2)
    fin_cases side <;> simp [Cell.shape, Cell.present, Mesh.cols] <;> (try split_ifs) <;> fun_prop)

end Cartan.CylinderObservableInverse
