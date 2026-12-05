import Cartan.Lib.CylinderNodalCellPairing

noncomputable section

open MeasureTheory Matrix

namespace Cartan.CylinderNodalAssembly

open CylinderNodalTests CylinderNodalTiling CylinderNodalPolarization CylinderNodalJets
  CylinderNodalIntegration CylinderNodalCellPairing MovingWindowForms

private theorem matrix_blocks {Index Cells : Type*} [Fintype Index] [Fintype Cells]
    (coeff : Index → ℝ) (blocks : Cells → Index → Index → ℝ) :
    -(coeff ⬝ᵥ ((Matrix.of fun first second => -(∑ cell, blocks cell first second)) *ᵥ coeff)) =
    ∑ cell, ∑ first, ∑ second, coeff first * coeff second * blocks cell first second := by
  calc
    _ = ∑ first, ∑ second, ∑ cell, coeff first * (blocks cell first second * coeff second) := by
      simp only [dotProduct, mulVec, of_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg,
        Finset.mul_sum, Finset.sum_mul]
    _ = ∑ first, ∑ cell, ∑ second, coeff first * (blocks cell first second * coeff second) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ cell, ∑ first, ∑ second, coeff first * (blocks cell first second * coeff second) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem evaluate_zero (form : Form) : evaluate form 0 = 0 := by
  simp [evaluate, Form.eval, quadratic]

theorem lipschitzValue_integral (moving : MovingData) (param shift : ℝ) (test : lipschitzTests) :
    lipschitzValue moving param shift test = ∫ radial : ℝ, ∫ angle in (0 : ℝ)..(Real.pi / 6),
      weight param (radial, angle) * evaluate (shiftedForm moving param shift radial angle)
        (testJet param test.val (radial, angle)) := rfl

theorem lipschitzValue_zero (moving : MovingData) (param shift : ℝ) :
    lipschitzValue moving param shift 0 = 0 := by
  simp [lipschitzValue, sliceValue, derivAxis, Form.eval, quadratic]

set_option maxRecDepth 65536 in
theorem trial_value (moving : MovingData) {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref)
    (upper shift : ℝ) (flux : Flux) (hc : coefficientControl moving param shift) (coeff : Coords 14280) :
    lipschitzValue moving param shift (trialMap hparam href upper coeff) =
      -Spectral.matrixValue (nodalTrial (cylinderCellForm moving param ref upper shift flux false)) coeff := by
  let test := trialMap hparam href upper coeff
  let kernel (cell : Cell .cylinder) (first second : Fin 14280) :=
    polarized moving param shift (physicalJet param ref upper cell first) (physicalJet param ref upper cell second)
  let pieces (cell : Cell .cylinder) (pos : ℝ × ℝ) := ∑ first, ∑ second,
    coeff first * coeff second * kernel cell first second pos
  have hkernel (cell : Cell .cylinder) (first second : Fin 14280) : IntegrableOn (kernel cell first second) (box upper cell) :=
    integrable_polarized hparam hc upper cell (continuous_physicalJet hparam href ..) (continuous_physicalJet hparam href ..)
  have hrow (cell : Cell .cylinder) (first : Fin 14280) : IntegrableOn (fun pos => ∑ second,
      coeff first * coeff second * kernel cell first second pos) (box upper cell) :=
    integrable_finsetSum _ fun second _ => (hkernel cell first second).const_mul _
  have hpieces cell : IntegrableOn (pieces cell) (box upper cell) := integrable_finsetSum _ fun first _ => hrow cell first
  let density (radial angle : ℝ) := weight param (radial, angle) * evaluate (shiftedForm moving param shift radial angle)
    (testJet param test.val (radial, angle))
  have hlocal cell pos (hp : pos ∈ box upper cell) : density pos.1 pos.2 = pieces cell pos := by
    simp only [density, test, Prod.mk.eta, testJet_inside hparam href upper cell coeff pos hp,
      evaluate_sum, Finset.mul_sum, pieces, kernel, polarized]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have htail radial angle (hout : radial < CylinderNodalGrid.start upper ∨ lastX upper < radial) : density radial angle = 0 := by
    simp only [density, test, testJet_tail hparam href upper coeff (radial, angle) hout, evaluate_zero, mul_zero]
  calc
    _ = ∑ cell, ∫ pos in box upper cell, pieces cell pos :=
      (lipschitzValue_integral moving param shift test).trans (integral_cells upper density pieces hpieces hlocal htail)
    _ = ∑ cell : Cell .cylinder, ∑ first, ∑ second, coeff first * coeff second *
        cellBilinear (cylinderCellForm moving param ref upper shift flux false cell) cell.weight
          (trialHat cell first) (trialHat cell second) := by
      apply Finset.sum_congr rfl
      intro cell _
      unfold pieces
      rw [integral_finsetSum _ (fun first _ => hrow cell first)]
      apply Finset.sum_congr rfl
      intro first _
      rw [integral_finsetSum _ (fun second _ => (hkernel cell first second).const_mul (coeff first * coeff second))]
      apply Finset.sum_congr rfl
      intro second _
      rw [integral_const_mul]
      exact congrArg (fun entry => coeff first * coeff second * entry)
        (integrated_pair moving hparam href upper shift flux hc cell first second)
    _ = _ := (matrix_blocks coeff (fun cell first second =>
      cellBilinear (cylinderCellForm moving param ref upper shift flux false cell) cell.weight
        (trialHat cell first) (trialHat cell second))).symm

end Cartan.CylinderNodalAssembly
