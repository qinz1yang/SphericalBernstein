import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.FoldedLabelReflection
import Cartan.Lib.FoldedSliceFrame

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.PhysicalOrderedPairReduction

abbrev latitudes := Icc (0 : ℝ) (Real.pi / 2)
abbrev labels := Icc (-(Real.pi / 6)) (Real.pi / 6)
abbrev positiveLabels := Icc (0 : ℝ) (Real.pi / 6)

def Supports (center : PhysicalCenter) (beta label otherBeta otherLabel : ℝ) : Prop :=
  let point := physicalFrame center beta label
  let chord := (physicalFrame center otherBeta otherLabel).1 - point.1
  chord ≠ 0 → 2 * |⟪point.2, chord⟫_ℝ| < 49 * ‖chord‖ ^ 2

theorem normal_norm_le_one (center : PhysicalCenter) (beta label : ℝ) :
    ‖(physicalFrame center beta label).2‖ ≤ 1 := by
  unfold physicalFrame foldedFrame
  dsimp only
  rw [FoldedSlice.rotate_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

private theorem mirror_sub (left right : Vec 4) :
    FoldedLabelReflection.mirror left - FoldedLabelReflection.mirror right =
      FoldedLabelReflection.mirror (left - right) := by
  ext index
  fin_cases index <;> simp [FoldedLabelReflection.mirror] <;> ring

private theorem mirror_inner (left right : Vec 4) :
    ⟪FoldedLabelReflection.mirror left, FoldedLabelReflection.mirror right⟫_ℝ = ⟪left, right⟫_ℝ := by
  simp [FoldedSlice.inner4, FoldedLabelReflection.mirror]

theorem supports_neg (center : PhysicalCenter) (beta label otherBeta otherLabel : ℝ) :
    Supports center beta (-label) otherBeta (-otherLabel) ↔ Supports center beta label otherBeta otherLabel := by
  have ne_iff (value : Vec 4) : FoldedLabelReflection.mirror value ≠ 0 ↔ value ≠ 0 := by
    rw [← norm_ne_zero_iff, FoldedLabelReflection.norm_mirror, norm_ne_zero_iff]
  simp only [Supports, physicalFrame, FoldedLabelReflection.frame_neg, mirror_sub, inner_neg_left,
    mirror_inner, abs_neg, FoldedLabelReflection.norm_mirror, ne_iff]

theorem ordered_of_positive {center : PhysicalCenter}
    (positive : ∀ beta ∈ latitudes, ∀ label ∈ positiveLabels,
      ∀ otherBeta ∈ latitudes, ∀ otherLabel ∈ labels, Supports center beta label otherBeta otherLabel) :
    PhysicalTubeTransfer.OrderedSupport center := by
  intro beta hbeta label hlabel otherBeta hotherBeta otherLabel hotherLabel
  change Supports center beta label otherBeta otherLabel
  obtain ⟨hlower, hupper⟩ := hlabel
  by_cases nonneg : 0 ≤ label
  · exact positive beta hbeta label ⟨nonneg, hupper⟩ otherBeta hotherBeta otherLabel hotherLabel
  · apply (supports_neg center beta label otherBeta otherLabel).mp
    exact positive beta hbeta (-label) ⟨by linarith, by linarith⟩ otherBeta hotherBeta (-otherLabel)
      ⟨by linarith [hotherLabel.2], by linarith [hotherLabel.1]⟩

def acceleration (dim : ℕ) : ℝ := if dim = 4 then 15 else 17

theorem acceleration_pos (dim : ℕ) : 0 < acceleration dim := by unfold acceleration; split <;> norm_num

theorem ordered_of_near {dim : ℕ} {center : PhysicalCenter} (check : baseChord dim center)
    (near : ∀ beta ∈ latitudes, ∀ label ∈ positiveLabels, ∀ otherBeta ∈ latitudes, ∀ otherLabel ∈ labels,
      (‖sourceSection beta label - sourceSection otherBeta otherLabel‖ < 2 / (7 * acceleration dim) ∨
        ∀ xx ∈ uIcc beta otherBeta, ∀ zz ∈ uIcc label otherLabel,
          ‖(physicalFrame center xx zz).1 - (physicalFrame center beta label).1‖ < 2 / acceleration dim) →
      Supports center beta label otherBeta otherLabel) : PhysicalTubeTransfer.OrderedSupport center := by
  apply ordered_of_positive
  intro beta hbeta label hlabel otherBeta hotherBeta otherLabel hotherLabel
  rcases check beta hbeta label hlabel otherBeta hotherBeta otherLabel hotherLabel with far | short | box | direct
  · intro _
    let chord := (physicalFrame center otherBeta otherLabel).1 - (physicalFrame center beta label).1
    change 2 / 49 < ‖chord‖ at far
    have bound := (abs_real_inner_le_norm (physicalFrame center beta label).2 chord).trans
      (mul_le_mul_of_nonneg_right (normal_norm_le_one center beta label) (norm_nonneg chord))
    change 2 * |⟪_, chord⟫_ℝ| < 49 * ‖chord‖ ^ 2
    nlinarith only [bound, mul_pos (show 0 < 49 * ‖chord‖ - 2 by linarith) (show 0 < ‖chord‖ by linarith)]
  · exact near beta hbeta label hlabel otherBeta hotherBeta otherLabel hotherLabel (.inl short)
  · exact near beta hbeta label hlabel otherBeta hotherBeta otherLabel hotherLabel (.inr box)
  · exact fun _ => direct.2

end Cartan.PhysicalOrderedPairReduction
