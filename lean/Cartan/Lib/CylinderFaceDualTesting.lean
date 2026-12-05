import Cartan.Lib.CylinderObservableInverse
import Cartan.Lib.CellSchurSquareCompletion

noncomputable section

open Matrix

namespace Cartan.CylinderFaceDualTesting

open BoundedCellAverages CellObservableJets CellSchurMoments CylinderObservableInverse

def momentVector (cell : Cell .cylinder) (height : Field ℝ) : Coords 4 := fun side =>
  cell.average fun time angle => cell.shape side time angle * derivAxis (faceAxis side) height time angle

def correctionVector (cell : Cell .cylinder) (field : Field Form) : Coords 4 := fun side =>
  cell.average fun time angle => cell.shape side time angle *
    ((field time angle).principal⁻¹ *ᵥ (field time angle).linear) (faceAxis side)

def driftValue (cell : Cell .cylinder) (field : Field Form) (height : Field ℝ) :=
  cell.average fun time angle => (field time angle).linear ⬝ᵥ cellGradient height time angle

def driftCost (cell : Cell .cylinder) (field : Field Form) :=
  cell.average fun time angle => quadratic (field time angle).principal⁻¹ (field time angle).linear

private def liftFaces (coeff : Coords 4) : Coords 2 := ∑ side, Pi.single (faceAxis side) (coeff side)

private theorem lift_dot (coeff : Coords 4) (vector : Coords 2) :
    liftFaces coeff ⬝ᵥ vector = ∑ side, coeff side * vector (faceAxis side) := by
  simp only [liftFaces, sum_dotProduct, single_dotProduct]

private theorem lift_quadratic (coeff : Coords 4) (matrix : SqMat 2) :
    quadratic matrix (liftFaces coeff) = ∑ row, ∑ col, coeff row * (coeff col * matrix (faceAxis row) (faceAxis col)) := by
  rw [quadratic, lift_dot]
  simp only [liftFaces, Matrix.mulVec_sum, Finset.sum_apply, Matrix.mulVec_single, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  change coeff row * (matrix (faceAxis row) (faceAxis col) * coeff col) = _
  ring

theorem point_test (matrix : SqMat 2) (positive : matrix.PosDef) (linear gradient : Coords 2)
    (multiplier psi : Coords 4) (shift : ℝ) :
    2 * ((∑ side, multiplier side * (psi side * gradient (faceAxis side))) +
      shift * ∑ side, multiplier side * (psi side * (matrix⁻¹ *ᵥ linear) (faceAxis side))) -
      (∑ row, multiplier row * ∑ col, multiplier col * (psi row * psi col * matrix⁻¹ (faceAxis row) (faceAxis col))) ≤
    quadratic matrix gradient + (2 * shift) * (linear ⬝ᵥ gradient) + shift ^ 2 * quadratic matrix⁻¹ linear := by
  let coeff : Coords 4 := fun side => multiplier side * psi side
  let trial := liftFaces coeff
  have bound := CellSchurSquareCompletion.inverse_pairing positive gradient (trial - shift • linear)
  have symm := positive.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x := linear) (y := trial)
  have sqexp : quadratic matrix⁻¹ (trial - shift • linear) = quadratic matrix⁻¹ trial -
      2 * shift * (trial ⬝ᵥ matrix⁻¹ *ᵥ linear) + shift ^ 2 * quadratic matrix⁻¹ linear := by
    simp only [quadratic, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, symm]
    ring
  rw [sqexp, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm gradient trial,
    dotProduct_comm gradient linear] at bound
  have sqeq : quadratic matrix⁻¹ trial = ∑ row, multiplier row * ∑ col,
      multiplier col * (psi row * psi col * matrix⁻¹ (faceAxis row) (faceAxis col)) := by
    rw [lift_quadratic]
    simp only [Finset.mul_sum, coeff]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    ring
  rw [sqeq] at bound
  simp only [trial, lift_dot, coeff, mul_assoc] at bound ⊢
  linarith

private def pairing (v : Coords 4) (quantities : Fin 4 → Observable) := ∑ i, v i • quantities i

private theorem pairing_at (v : Coords 4) (quantities : Fin 4 → Observable) (point : ℝ × ℝ) :
    (pairing v quantities).val point = ∑ i, v i * (quantities i).val point := by
  simp [pairing]

private theorem pairing_mean (cell : Cell .cylinder) (v : Coords 4) (quantities : Fin 4 → Observable) :
    mean cell (pairing v quantities) = v ⬝ᵥ (fun side => mean cell (quantities side)) := by
  simp [pairing, dotProduct]

set_option maxHeartbeats 1200000 in
theorem averaged_test (cell : Cell .cylinder) (field : Field Form) (bounds : LocalBounds) (height : Field ℝ)
    (regular : regularCoefficients field) (valid : bounds.valid cell field) (smooth : ContDiff ℝ 1 height.uncurry)
    (v : Coords 4) (shift : ℝ) :
    2 * (v ⬝ᵥ momentVector cell height + shift * (v ⬝ᵥ correctionVector cell field)) -
      quadratic (localGram cell field) v ≤ gradientEnergy cell field height +
      (2 * shift) * driftValue cell field height + shift ^ 2 * driftCost cell field := by
  let inverse := Matrix.of (inverseEntry regular valid)
  let dual := inverse *ᵥ drift regular
  let moments := fun side => shape cell side * grad smooth (faceAxis side)
  let correction := fun side => shape cell side * dual (faceAxis side)
  let gram := fun first second => shape cell first * shape cell second * inverse (faceAxis first) (faceAxis second)
  let lin := drift regular ⬝ᵥ grad smooth
  let cost := drift regular ⬝ᵥ dual
  have dual_at (point : ℝ × ℝ) (axis : Fin 2) : (dual axis).val point =
      ((field point.1 point.2).principal⁻¹ *ᵥ (field point.1 point.2).linear) axis := by
    rw [← eval_apply point (dual axis)]; simp only [dual, Matrix.mulVec, dotProduct, map_sum, map_mul]; rfl
  have lin_at (point : ℝ × ℝ) : lin.val point = (field point.1 point.2).linear ⬝ᵥ cellGradient height point.1 point.2 := by
    rw [← eval_apply point lin]; simp only [lin, dotProduct, map_sum, map_mul]; rfl
  have cost_at (point : ℝ × ℝ) : cost.val point = quadratic (field point.1 point.2).principal⁻¹ (field point.1 point.2).linear := by
    rw [← eval_apply point cost]; simp only [cost, quadratic, dotProduct, map_sum, map_mul, eval_apply, dual_at]; rfl
  have corr_at (point : ℝ × ℝ) (side : Fin 4) : (correction side).val point =
      cell.shape side point.1 point.2 * ((field point.1 point.2).principal⁻¹ *ᵥ (field point.1 point.2).linear) (faceAxis side) := by
    simp only [correction, Subalgebra.coe_mul, Pi.mul_apply, dual_at]; rfl
  have moment_at (point : ℝ × ℝ) (side : Fin 4) : (moments side).val point =
      cell.shape side point.1 point.2 * cellGradient height point.1 point.2 (faceAxis side) := rfl
  have gram_at (point : ℝ × ℝ) (row col : Fin 4) : (gram row col).val point =
      cell.shape row point.1 point.2 * cell.shape col point.1 point.2 *
        (field point.1 point.2).principal⁻¹ (faceAxis row) (faceAxis col) := rfl
  have step : mean cell ((2 : ℝ) • (pairing v moments + shift • pairing v correction) -
      pairing v (fun row => pairing v (gram row))) ≤ mean cell (energy regular smooth + (2 * shift) • lin + shift ^ 2 • cost) := by
    apply mean_mono
    intro point hp
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairing_at, energy_at, cost_at, lin_at, corr_at, moment_at, gram_at]
    exact point_test _ (valid.1 _ _ hp).1 (field point.1 point.2).linear (cellGradient height point.1 point.2)
      v (fun side => cell.shape side point.1 point.2) shift
  simp only [map_sub, map_add, map_smul, smul_eq_mul, pairing_mean, mean_energy] at step
  simp only [mean_eq, corr_at, cost_at, lin_at] at step
  convert step using 1 <;> try rfl
  change 2 * _ - _ = 2 * _ - _
  congr 1
  change (v ⬝ᵥ ((localGram cell field) *ᵥ v)) = _
  congr 1
  funext side
  exact dotProduct_comm _ _

end Cartan.CylinderFaceDualTesting
