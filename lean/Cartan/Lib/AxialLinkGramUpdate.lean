import Cartan.Lib.RoundCodimensionTwoTrace
import Cartan.Lib.RoundAxialCoordinates

noncomputable section

open scoped InnerProductSpace Matrix

namespace Cartan.AxialLinkJacobian

open Cartan.Round

theorem axial_gram_contraction (tangent : Fin 5 → Space 7) (point normal : Space 7)
    (indep : LinearIndependent ℝ tangent) (pp : ⟪point, point⟫_ℝ = 1)
    (nn : ⟪normal, normal⟫_ℝ = 1) (pn : ⟪point, normal⟫_ℝ = 0)
    (tp : ∀ idx, ⟪tangent idx, point⟫_ℝ = 0) (tn : ∀ idx, ⟪tangent idx, normal⟫_ℝ = 0) :
    (∑ row, ∑ col, (Matrix.gram ℝ tangent)⁻¹ row col *
        (axial (tangent col) * axial (tangent row))) = 1 - axial point ^ 2 - axial normal ^ 2 := by
  let pole : Space 7 := axis (Fin.last 6)
  let height : Space 7 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (Fin.last 6)).toLinearMap
  let form : LinearMap.BilinForm ℝ (Space 7) := height.smulRight height
  have form_eval (left right : Space 7) : form left right = axial left * axial right := rfl
  have coord (idx : Fin 7) (vec : Space 7) : ⟪axis idx, vec⟫_ℝ = vec idx := by
    simp [axis, EuclideanSpace.inner_single_left]
  let residual := pole - axial point • point - axial normal • normal
  have entry (idx : Fin 7) : axial (axis idx - ⟪axis idx, point⟫_ℝ • point -
      ⟪axis idx, normal⟫_ℝ • normal) = residual idx := by
    simp only [residual, pole, axial, coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp [axis, PiLp.single_apply, eq_comm, mul_comm]
  have obs := codimensionTwo_frame_trace tangent point normal form indep pp nn pn tp tn
  change (∑ idx : Fin 7, _ ) = ∑ row, ∑ col, (Matrix.gram ℝ tangent)⁻¹ row col *
      (axial (tangent col) * axial (tangent row)) at obs
  rw [← obs]
  simp only [form_eval, entry]
  have norm_eq : ∑ idx, residual idx * residual idx = ⟪residual, residual⟫_ℝ := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  rw [norm_eq]
  have pole_p : ⟪pole, point⟫_ℝ = axial point := coord _ _
  have pole_n : ⟪pole, normal⟫_ℝ = axial normal := coord _ _
  have pole_unit : ⟪pole, pole⟫_ℝ = 1 := by simp [pole, axis]
  simp only [residual, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    pp, nn, pn, (real_inner_comm point normal).trans pn, pole_p, pole_n,
    (real_inner_comm pole point).trans pole_p, (real_inner_comm pole normal).trans pole_n, pole_unit]
  ring

theorem det_rank_one_metric {dim : ℕ} (gram : Square dim) (unit : IsUnit gram.det)
    (height : Fin dim → ℝ) (coeff : ℝ) :
    (Matrix.of fun row col => gram row col + coeff * height row * height col).det =
      gram.det * (1 + coeff * ∑ row, ∑ col, gram⁻¹ row col * (height col * height row)) := by
  classical
  let front := Matrix.replicateCol Unit (fun idx => coeff * height idx)
  let back := Matrix.replicateRow Unit height
  have eqn : (Matrix.of fun row col => gram row col + coeff * height row * height col) =
      gram + front * back := by
    ext row col
    simp [front, back, Matrix.mul_apply]
  rw [eqn, Matrix.det_add_mul _ _ unit, Matrix.det_unique (1 + back * gram⁻¹ * front), Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_assoc]
  congr 2
  simp only [Matrix.mul_apply, back, front, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  ring

end Cartan.AxialLinkJacobian
