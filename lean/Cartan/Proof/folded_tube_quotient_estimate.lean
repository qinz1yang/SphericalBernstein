import Cartan.Spec.folded_tube_quotient_estimate
import Cartan.Lib.FoldedTubeMetricRank
import Mathlib.Analysis.Matrix.Order

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Cartan.Proof

private theorem quotientMetric_posSemidef (points : Field (Vec 3)) (param : ℝ)
    (coord : Coords 6) : (tubeMetric points param coord).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext row col
    simp [tubeMetric, Matrix.conjTranspose_apply, real_inner_comm, and_comm]
  · intro test
    simp only [star_trivial]
    change 0 ≤ quadratic (tubeMetric points param coord) test
    rw [FoldedTubeMetricRank.quadratic_tubeMetric]
    positivity

theorem folded_tube_quotient_estimate : Cartan.Spec.folded_tube_quotient_estimate := by
  intro bound loss boundNonneg lossPos
  let tolerance := loss / (2 + 4 * bound)
  have denomPos : 0 < 2 + 4 * bound := by positivity
  have tolPos : 0 < tolerance := div_pos lossPos denomPos
  have budget : tolerance * (2 + 4 * bound) = loss := div_mul_cancel₀ _ denomPos.ne'
  have valueBudget : 2 * tolerance ≤ loss := by
    nlinarith [mul_nonneg tolPos.le boundNonneg]
  refine ⟨tolerance, tolPos, ?_⟩
  intro points param coord
  dsimp only
  intro jac err frozen sampled jacJet errJet frozenJet sampledJet jacLower jacBound
    errBound errJetBound valueBalance jetBalance
  have jacPos : 0 < jac := by linarith
  have halfValue : (1 / 2 : ℝ) * |sampled - frozen| ≤ |err| := by
    rw [valueBalance, abs_mul, abs_of_pos jacPos]
    exact mul_le_mul_of_nonneg_right jacLower (abs_nonneg _)
  have valueDiff : |sampled - frozen| ≤ 2 * tolerance := by linarith
  let metric := (tubeMetric points param coord)⁻¹
  have metricPSD : metric.PosSemidef := (quotientMetric_posSemidef points param coord).inv
  obtain ⟨factor, factorEq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp metricPSD.nonneg
  let image (covector : Coords 6) : Vec 6 := WithLp.toLp 2 (factor *ᵥ covector)
  have lengthEq (covector : Coords 6) :
      FoldedTubeVolumeJets.jetLength points param coord covector = ‖image covector‖ := by
    change Real.sqrt (quadratic metric covector) = ‖image covector‖
    rw [EuclideanSpace.norm_eq, quadratic, factorEq, Matrix.star_eq_conjTranspose,
      ← Matrix.mulVec_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.dotProduct_transpose_mulVec]
    congr 1
    simp [image, dotProduct, Real.norm_eq_abs, pow_two]
  have imageAdd (left right : Coords 6) : image (left + right) = image left + image right := by
    simp [image, Matrix.mulVec_add]
  have imageSmul (scalar : ℝ) (covector : Coords 6) :
      image (scalar • covector) = scalar • image covector := by
    simp [image, Matrix.mulVec_smul]
  have errNorm : ‖image errJet‖ ≤ tolerance := by
    rw [← lengthEq, FoldedTubeVolumeJets.jetLength]
    exact (Real.sqrt_lt' tolPos).2 errJetBound |>.le
  have jacNorm : ‖image jacJet‖ ≤ bound := by simpa only [lengthEq] using jacBound
  have dividedIdentity : jac • image (sampledJet - frozenJet) =
      image errJet - (sampled - frozen) • image jacJet := by
    conv_rhs => rw [jetBalance, imageAdd, imageSmul, imageSmul]
    exact (eq_sub_iff_add_eq).2 rfl
  have halfJet : (1 / 2 : ℝ) * ‖image (sampledJet - frozenJet)‖ ≤
      ‖image errJet‖ + |sampled - frozen| * ‖image jacJet‖ := calc
    _ ≤ jac * ‖image (sampledJet - frozenJet)‖ :=
      mul_le_mul_of_nonneg_right jacLower (norm_nonneg _)
    _ = ‖jac • image (sampledJet - frozenJet)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos jacPos]
    _ ≤ _ := by
      rw [dividedIdentity, ← Real.norm_eq_abs, ← norm_smul]
      exact norm_sub_le _ _
  have productBound : |sampled - frozen| * ‖image jacJet‖ ≤ 2 * tolerance * bound :=
    mul_le_mul valueDiff jacNorm (norm_nonneg _) (by positivity)
  have jetDiff : ‖image (sampledJet - frozenJet)‖ ≤ loss := by
    nlinarith only [halfJet, errNorm, productBound, budget]
  constructor
  · calc
      |sampled| = |(sampled - frozen) + frozen| := by rw [sub_add_cancel]
      _ ≤ |sampled - frozen| + |frozen| := abs_add_le _ _
      _ ≤ |frozen| + loss := by linarith
  · rw [lengthEq, lengthEq]
    calc
      ‖image sampledJet‖ = ‖image (sampledJet - frozenJet) + image frozenJet‖ := by
        rw [← imageAdd, sub_add_cancel]
      _ ≤ ‖image (sampledJet - frozenJet)‖ + ‖image frozenJet‖ := norm_add_le _ _
      _ ≤ ‖image frozenJet‖ + loss := by linarith

end Cartan.Proof
