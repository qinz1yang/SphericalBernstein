import Cartan.Lib.CylinderFaceDualTesting

noncomputable section

open Matrix

namespace Cartan.CylinderCertifiedSchurBlock

open CellSchurMoments CylinderFaceDualTesting CellSchurSquareCompletion BoundedCellAverages

theorem gram_bound {gram upper : SqMat 4} (positive : upper.PosDef) (domination : (upper - gram).PosSemidef)
    (moments correction data : Coords 4) (shift budget : ℝ) (identity : data = moments + shift • correction)
    (test : ∀ v, 2 * (v ⬝ᵥ moments + shift * (v ⬝ᵥ correction)) - quadratic gram v ≤ budget) :
    quadratic upper⁻¹ data ≤ budget := by
  let v := upper⁻¹ *ᵥ data
  have cancel : upper *ᵥ v = data := by
    rw [show v = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr positive.det_pos.ne'), Matrix.one_mulVec]
  have gram_le := domination.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at gram_le
  have bound := test v
  have pairing : v ⬝ᵥ data = v ⬝ᵥ moments + shift * (v ⬝ᵥ correction) := by
    conv_lhs => arg 2; rw [identity]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [← pairing, quadratic] at bound
  rw [cancel] at gram_le
  change data ⬝ᵥ v ≤ budget
  rw [dotProduct_comm data v]
  linarith

private def offset (cell : Cell .cylinder) (field : Field Form) (bounds : LocalBounds) : Coords 4 :=
  fun side => if cell.present side then 1 - correctionVector cell field side / bounds.eta else 0

private theorem offset_identity (cell : Cell .cylinder) (field : Field Form) (bounds : LocalBounds) (height : Field ℝ) :
    shapeMoments cell height - cell.average height • offset cell field bounds =
      momentVector cell height + (cell.average height / bounds.eta) • correctionVector cell field := by
  funext side
  by_cases present : cell.present side
  · simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, shapeMoments, offset, present, ↓reduceIte, momentVector]
    ring
  · have no_shape (time angle : ℝ) : cell.shape side time angle = 0 := by simp [Cell.shape, present]
    simp [shapeMoments, offset, present, momentVector, correctionVector, no_shape, Cell.average, squareIntegral]

theorem certified (cell : Cell .cylinder) (field : Field Form) (bounds : LocalBounds) (height : Field ℝ)
    (regular : regularCoefficients field) (valid : bounds.valid cell field) (pivot : 0 < (localSchur bounds cell field).1)
    (smooth : ContDiff ℝ 1 height.uncurry) :
    quadratic (localSchur bounds cell field).2 (shapeMoments cell height) ≤ meanModeEnergy bounds cell field height := by
  let mean := cell.average height
  let shift := mean / bounds.eta
  let faces := shapeMoments cell height
  let xi := offset cell field bounds
  let principal := bounds.eta • bounds.gramUpper⁻¹
  let cost := cell.average (bounds.pot field) + bounds.tau + driftCost cell field / bounds.eta
  let remaining := faces - mean • xi
  have checks := valid
  obtain ⟨_, _, _, _, _, _, _, _, eta_pos, _, upper_pos, gram_le⟩ := checks
  have compare := gram_bound upper_pos gram_le (momentVector cell height) (correctionVector cell field)
    remaining shift _ (offset_identity cell field bounds height) (averaged_test cell field bounds height regular valid smooth · shift)
  change quadratic bounds.gramUpper⁻¹ remaining ≤ gradientEnergy cell field height +
    (2 * shift) * driftValue cell field height + shift ^ 2 * driftCost cell field at compare
  have major : quadratic principal remaining - cost * mean ^ 2 ≤ bounds.eta * gradientEnergy cell field height +
      2 * mean * driftValue cell field height - (cell.average (bounds.pot field) + bounds.tau) * mean ^ 2 := by
    have scaled := mul_le_mul_of_nonneg_left compare eta_pos.le
    change quadratic (bounds.eta • bounds.gramUpper⁻¹) remaining - _ ≤ _
    rw [quadratic, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change bounds.eta * quadratic bounds.gramUpper⁻¹ remaining - _ ≤ _
    calc
      _ ≤ bounds.eta * (gradientEnergy cell field height + (2 * shift) * driftValue cell field height +
            shift ^ 2 * driftCost cell field) - cost * mean ^ 2 := sub_le_sub_right scaled _
      _ = _ := by dsimp only [shift, cost]; field_simp [eta_pos.ne']; ring
  have symm : principal.IsSymm := upper_pos.inv.isHermitian.isSymm.smul _
  have block := pivot_bound symm xi faces cost mean (squareIntegral cell.weight) (weight_pos cell).le pivot
  exact block.trans (mul_le_mul_of_nonneg_left major (weight_pos cell).le)

end Cartan.CylinderCertifiedSchurBlock
