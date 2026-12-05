import Cartan.Lib.FaceBoxAverages
import Cartan.Lib.FaceSchurCompletion

noncomputable section

open Matrix
open scoped Matrix

namespace Cartan.FaceMomentGradient

open FaceBoxAverages FaceSchurCompletion

theorem coercivity {matrix : SqMat 2} (positive : matrix.PosDef) {variance : ℝ} (hv : 0 < variance)
    (dual : ∀ vec, quadratic matrix⁻¹ vec ≤ variance * ∑ idx, vec idx ^ 2 / (1/2 : ℝ)) (vel : Coords 2) :
    (vel 0 ^ 2 + vel 1 ^ 2) / 2 ≤ variance * quadratic matrix vel := by
  let factor := (2 * variance)⁻¹
  have lower := dual_gradient_bound positive vel (factor • vel)
  have upper := dual (factor • vel)
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at lower
  simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at upper
  have combined := (sub_le_sub_left upper (2 * (factor * vel 0 * vel 0 + factor * vel 1 * vel 1))).trans lower
  unfold factor at combined
  field_simp [hv.ne'] at combined
  nlinarith only [combined]

theorem face_dual {matrix : SqMat 2} (positive : matrix.PosDef) (vel : Coords 2)
    (shape coeff : Coords 4) :
    2 * (∑ face, coeff face * (shape face * vel (faceAxis face))) -
      (∑ first, coeff first * ∑ second, coeff second *
        (shape first * shape second * matrix⁻¹ (faceAxis first) (faceAxis second))) ≤ quadratic matrix vel := by
  let load : Coords 2 := ![coeff 0 * shape 0 + coeff 1 * shape 1, coeff 2 * shape 2 + coeff 3 * shape 3]
  apply le_trans _ (dual_gradient_bound positive vel load)
  apply le_of_eq
  simp [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, load, faceAxis]
  ring

theorem integrated_dual {dim : ℕ} (cell : Cell (.physical dim)) (matrix : Point → SqMat 2)
    (pos : ∀ point ∈ box, (matrix point).PosDef) (gradient : Fin 2 → bounded) (shapes : Fin 4 → bounded)
    (inverse : Fin 2 → Fin 2 → bounded) (inv_eq : ∀ row col point, (inverse row col).val point = (matrix point)⁻¹ row col)
    (hint : MeasureTheory.IntegrableOn (fun point => (weight cell).val point *
      quadratic (matrix point) (fun axis => (gradient axis).val point)) box) (coeff : Coords 4) :
    2 * (coeff ⬝ᵥ (fun face => expect cell (shapes face * gradient (faceAxis face)))) -
      quadratic (Matrix.of fun first second => expect cell (shapes first * shapes second *
        inverse (faceAxis first) (faceAxis second))) coeff ≤
      raw cell (fun point => quadratic (matrix point) (fun axis => (gradient axis).val point)) := by
  let linear : bounded := ∑ face, coeff face • (shapes face * gradient (faceAxis face))
  let quad : bounded := ∑ first, coeff first • ∑ second, coeff second • (shapes first * shapes second *
    inverse (faceAxis first) (faceAxis second))
  let lhs : bounded := (2 : ℝ) • linear - quad
  have pointwise (point : Point) (inside : point ∈ box) : lhs.val point ≤
      quadratic (matrix point) (fun axis => (gradient axis).val point) := by
    have expansion : lhs.val point = 2 * (∑ face, coeff face * ((shapes face).val point * (gradient (faceAxis face)).val point)) -
        (∑ first, coeff first * ∑ second, coeff second * ((shapes first).val point * (shapes second).val point *
          (matrix point)⁻¹ (faceAxis first) (faceAxis second))) := by
      simp [lhs, linear, quad, Finset.sum_apply, inv_eq, Algebra.smul_def]
    rw [expansion]
    exact face_dual (pos point inside) (fun axis => (gradient axis).val point) (fun face => (shapes face).val point) coeff
  have estimate := raw_le cell (integrable (weight cell * lhs)) hint pointwise
  change expect cell lhs ≤ _ at estimate
  simpa only [lhs, linear, quad, map_sub, map_sum, map_smul, smul_eq_mul, quadratic, dotProduct,
    Matrix.mulVec, Matrix.of_apply, mul_comm (expect cell _) (coeff _)] using estimate

end Cartan.FaceMomentGradient
