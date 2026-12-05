import Cartan.Lib.AxialLinkGramUpdate
import Cartan.Lib.AxialLinkStretchMetric
import Cartan.Lib.AxialLinkWeightPowers

noncomputable section

open scoped InnerProductSpace Matrix

namespace Cartan.AxialLinkJacobian

open Cartan.Round Cartan.Axial

theorem horizontal_area_of_frame {dim : ℕ} {chart : Space 5 → Space 7} {base : Space 5}
    (diff : DifferentiableAt ℝ chart base) (indep : LinearIndependent ℝ (first chart base))
    (normal : Space 7) (pp : ⟪chart base, chart base⟫_ℝ = 1) (nn : ⟪normal, normal⟫_ℝ = 1)
    (pn : ⟪chart base, normal⟫_ℝ = 0) (tp : ∀ idx, ⟪first chart base idx, chart base⟫_ℝ = 0)
    (tn : ∀ idx, ⟪first chart base idx, normal⟫_ℝ = 0)
    {scale : ℝ} (pos : 0 < scale) (small : scale ≤ 1) (direction : Space dim) (unit : ‖direction‖ = 1) :
    areaElement (fun coord => liftPoint scale (chart coord) direction) base =
      normalLength scale (axial normal) / (Real.sqrt scale * dilationLength scale (axial (chart base)) ^ 6) *
        areaElement chart base := by
  let height := axial (chart base)
  let component := axial normal
  let len := dilationLength scale height
  let coeff := (scale⁻¹ - 1) / len ^ 2
  let tangent := first chart base
  let gram := Matrix.gram ℝ tangent
  let update : Square 5 := Matrix.of fun row col => gram row col + coeff * axial (tangent row) * axial (tangent col)
  obtain ⟨len_pos, len_sq⟩ := length_data pos small height
  change 0 < len at len_pos
  change len ^ 2 = 1 + (scale⁻¹ - 1) * height ^ 2 at len_sq
  have metric_eq : metric (fun coord => liftPoint scale (chart coord) direction) base = len⁻¹ ^ 2 • update := by
    ext row col
    exact lift_metric_entry diff pos direction unit pp tp len_pos len_sq row col
  have gram_pos : 0 < gram.det := (Matrix.posDef_gram_of_linearIndependent indep).det_pos
  have update_det := det_rank_one_metric gram (isUnit_iff_ne_zero.mpr gram_pos.ne')
    (fun idx => axial (tangent idx)) coeff
  change update.det = gram.det * (1 + coeff * _) at update_det
  have contract := axial_gram_contraction tangent (chart base) normal indep pp nn pn tp tn
  change (∑ row, ∑ col, gram⁻¹ row col * (axial (tangent col) * axial (tangent row))) =
    1 - height ^ 2 - component ^ 2 at contract
  rw [contract] at update_det
  have factor : 1 + coeff * (1 - height ^ 2 - component ^ 2) =
      (1 - (1 - scale) * component ^ 2) / (scale * len ^ 2) := by
    dsimp only [coeff]
    field_simp [pos.ne', len_pos.ne'] at len_sq ⊢
    nlinarith only [len_sq]
  have root_pos := Real.sqrt_pos.2 pos
  have determinant : (metric (fun coord => liftPoint scale (chart coord) direction) base).det =
      (Real.sqrt scale * len ^ 6)⁻¹ ^ 2 * ((1 - (1 - scale) * component ^ 2) * gram.det) := by
    rw [metric_eq, Matrix.det_smul, update_det, factor]
    simp only [Fintype.card_fin]
    field_simp [pos.ne', len_pos.ne', root_pos.ne']
    grind only [Real.sq_sqrt pos.le]
  unfold areaElement
  rw [determinant, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul' _ gram_pos.le,
    Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg root_pos.le (pow_nonneg len_pos.le _)))]
  change (Real.sqrt scale * len ^ 6)⁻¹ * (normalLength scale component * Real.sqrt gram.det) =
    normalLength scale component / (Real.sqrt scale * len ^ 6) * Real.sqrt gram.det
  ring

end Cartan.AxialLinkJacobian
