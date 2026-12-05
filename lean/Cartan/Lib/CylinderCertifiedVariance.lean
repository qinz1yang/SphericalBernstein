import Cartan.Lib.CylinderProductVariance
import Cartan.Lib.CellObservableJets
import Cartan.Lib.CellSchurSquareCompletion
import Cartan.Spec.cartan_cylinder_cell_dual_variance

noncomputable section

open Matrix

namespace Cartan.CylinderCertifiedVariance

open BoundedCellAverages CellObservableJets CellSchurMoments CylinderProductVariance

theorem dual_diagonal {matrix : SqMat 2} (positive : matrix.PosDef) {nu horizontal vertical : ℝ}
    (nu_pos : 0 < nu) (hp : 0 < horizontal) (vp : 0 < vertical)
    (bound : ∀ vector, quadratic matrix⁻¹ vector ≤ nu * (vector 0 ^ 2 / horizontal + vector 1 ^ 2 / vertical))
    (gradient : Coords 2) : horizontal * gradient 0 ^ 2 + vertical * gradient 1 ^ 2 ≤ nu * quadratic matrix gradient := by
  let test : Coords 2 := ![horizontal * gradient 0 / nu, vertical * gradient 1 / nu]
  have step := CellSchurSquareCompletion.inverse_pairing positive gradient test
  have cap := bound test
  have inequality := step.trans (add_le_add le_rfl cap)
  simp only [dotProduct, Fin.sum_univ_two, test, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at inequality
  field_simp [nu_pos, hp, vp] at inequality
  nlinarith [mul_pos (mul_pos nu_pos hp) vp]

theorem certified : Spec.cartan_cylinder_cell_dual_variance := by
  intro cell field bounds height regular valid smooth
  have variance := variance_bound cell smooth
  let diagonal := (1/8 : ℝ) • (grad smooth 0 ^ 2) + angularConstant cell • (grad smooth 1 ^ 2)
  have compare : mean cell diagonal ≤ mean cell (bounds.variance • energy regular smooth) := by
    apply mean_mono
    intro point member
    have fixed := valid.1 point.1 point.2 member
    have step := dual_diagonal fixed.1 valid.2.2.2.1 (show (0 : ℝ) < 1/8 by norm_num)
      (show 0 < angularConstant cell by unfold angularConstant; split <;> norm_num)
      (fun vector => by
        have bound := fixed.2.2.2 vector
        simpa [Fin.sum_univ_two, Mesh.cols, angularConstant] using bound)
      (cellGradient height point.1 point.2)
    change _ ≤ bounds.variance * (energy regular smooth).val point
    rw [energy_at]
    exact step
  rw [map_smul, mean_energy, smul_eq_mul] at compare
  refine variance.trans (le_trans (le_of_eq ?_) compare)
  simp only [diagonal, map_add, map_smul, smul_eq_mul, mean_eq]
  rfl

end Cartan.CylinderCertifiedVariance
