import Cartan.Lib.AngularResidualCurvature

noncomputable section

open Set Topology Filter
open scoped InnerProductSpace ContDiff Matrix

namespace Cartan.AngularResidualTraceRules

open Cartan.Round Cartan.Axial Cartan.NormalTube Cartan.AngularResidualGramRate Cartan.AngularResidualCurvature

variable {dim amb : ℕ}

def coordinates (chart : Space dim → Space amb) (base : Space dim) (vector : Space amb) : Space dim :=
  WithLp.toLp 2 (tangentCoeffs chart base vector)

theorem synthesis (chart : Space dim → Space amb) (base : Space dim) (vector : Space amb) :
    fderiv ℝ chart base (coordinates chart base vector) = tangentPart chart base vector :=
  clm_apply_eq_sum _ _

theorem heightDerivative_eq {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (chart : Space 5 → Space 7) (field : Space 5 → Target) (base : Space 5) :
    heightDerivative chart field base = fderiv ℝ field base (coordinates chart base pole) :=
  (clm_apply_eq_sum (fderiv ℝ field base) (coordinates chart base pole)).symm

theorem chartTrace_sub (chart : Space dim → Space amb) {left right : Space dim → Space amb} {base : Space dim}
    (leftDiff : DifferentiableAt ℝ left base) (rightDiff : DifferentiableAt ℝ right base) :
    chartTrace chart (left - right) base = chartTrace chart left base - chartTrace chart right base := by
  have eqn : (Matrix.of fun row col => ⟪first (left - right) base row, first chart base col⟫_ℝ) =
      (Matrix.of fun row col => ⟪first left base row, first chart base col⟫_ℝ) -
      (Matrix.of fun row col => ⟪first right base row, first chart base col⟫_ℝ) := by
    ext row col
    simp only [Matrix.of_apply, Matrix.sub_apply, (leftDiff.hasFDerivAt.sub rightDiff.hasFDerivAt).fderiv,
      _root_.sub_apply, inner_sub_left, first]
  simp only [chartTrace, eqn, Matrix.mul_sub, Matrix.trace_sub]

theorem chartTrace_smul (chart : Space dim → Space amb) {factor : Space dim → ℝ} {field : Space dim → Space amb}
    {base : Space dim} (scalarDiff : DifferentiableAt ℝ factor base) (fieldDiff : DifferentiableAt ℝ field base) :
    chartTrace chart (factor • field) base = factor base * chartTrace chart field base +
      fderiv ℝ factor base (coordinates chart base (field base)) := by
  have entry (row col) : ⟪first (factor • field) base row, first chart base col⟫_ℝ =
      factor base * ⟪first field base row, first chart base col⟫_ℝ +
      first factor base row * ⟪first chart base col, field base⟫_ℝ := by
    rw [first_eq_of_hasFDerivAt (scalarDiff.hasFDerivAt.smul fieldDiff.hasFDerivAt)]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
      real_inner_smul_left, first]
    rw [real_inner_comm (fderiv ℝ chart base (axis col)) (field base)]
  rw [clm_apply_eq_sum (fderiv ℝ factor base) (coordinates chart base (field base))]
  simp only [chartTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, entry,
    mul_add, Finset.sum_add_distrib, coordinates, WithLp.ofLp_toLp,
    tangentCoeffs, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro row _; apply Finset.sum_congr rfl; intro col _; ring
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro row _
    apply Finset.sum_congr rfl; intro col _; rw [metric_inv_symm chart base row col]; unfold first; ring

variable {carrier : Set (Space 7)} {normal : Space 7 → Space 7} {chart : Space 5 → Space 7}
  {domain : Set (Space 5)} {base : Space 5}

theorem coordinates_normal (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    coordinates chart base (normal (chart base)) = 0 := by
  apply PiLp.ext; intro idx
  simp [coordinates, tangentCoeffs, Matrix.mulVec, dotProduct, data.inner_first_N member]

theorem coordinates_heightTangent (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    coordinates chart base (heightTangent normal (chart base)) = coordinates chart base pole := by
  have pair (idx) : ⟪first chart base idx, heightTangent normal (chart base)⟫_ℝ = ⟪first chart base idx, pole⟫_ℝ := by
    simp only [heightTangent_eq, inner_sub_right, real_inner_smul_right, data.inner_first_N member,
      show ⟪first chart base idx, chart base⟫_ℝ = 0 from data.inner_dX_X member _, mul_zero, sub_zero]
  simp only [coordinates, tangentCoeffs, pair]

theorem chartTrace_normal (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    chartTrace chart (normal ∘ chart) base = -mean chart base (normal (chart base)) := by
  have entries : (Matrix.of fun row col => ⟪first (normal ∘ chart) base row, first chart base col⟫_ℝ) =
      -secondForm chart base (normal (chart base)) := by
    ext row col
    change ⟪first (normal ∘ chart) base row, first chart base col⟫_ℝ = -⟪second chart base row col, normal (chart base)⟫_ℝ
    rw [data.inner_firstN_firstX member, real_inner_comm (second chart base row col) (normal (chart base))]
  simp only [chartTrace, entries, Matrix.mul_neg, Matrix.trace_neg, mean, shape]

theorem normal_pair_symmetric (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain)
    (left right : Space 5) :
    ⟪fderiv ℝ (normal ∘ chart) base left, fderiv ℝ chart base right⟫_ℝ =
    ⟪fderiv ℝ (normal ∘ chart) base right, fderiv ℝ chart base left⟫_ℝ := by
  rw [clm_apply_eq_sum _ left, clm_apply_eq_sum _ right, clm_apply_eq_sum (fderiv ℝ (normal ∘ chart) base) right,
    clm_apply_eq_sum (fderiv ℝ chart base) left]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro row _; apply Finset.sum_congr rfl; intro col _
  change _ * (_ * ⟪first (normal ∘ chart) base row, first chart base col⟫_ℝ) =
    _ * (_ * ⟪first (normal ∘ chart) base col, first chart base row⟫_ℝ)
  rw [data.inner_firstN_firstX member, data.inner_firstN_firstX member, data.secondX_symm member col row]; ring

theorem component_deriv_tangent (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) (tangent : Space 5) :
    fderiv ℝ (axial ∘ (normal ∘ chart)) base tangent =
      ⟪fderiv ℝ chart base tangent, heightDerivative chart (normal ∘ chart) base⟫_ℝ := by
  let axisMap := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)
  have chain := (axisMap.hasFDerivAt.comp base (data.diffN member).hasFDerivAt).fderiv
  have pair : ⟪fderiv ℝ (normal ∘ chart) base tangent, heightTangent normal (chart base)⟫_ℝ =
      axial (fderiv ℝ (normal ∘ chart) base tangent) := by
    simp only [heightTangent_eq, inner_sub_right, real_inner_smul_right, data.inner_dN_X member,
      data.inner_dN_N member, mul_zero, sub_zero]
    exact (real_inner_comm pole _).trans (pole_inner _)
  change fderiv ℝ (axisMap ∘ (normal ∘ chart)) base tangent = _
  rw [chain]
  change axial (fderiv ℝ (normal ∘ chart) base tangent) = _
  rw [← pair, ← tangentPart_pole data member, ← synthesis, normal_pair_symmetric data member,
    heightDerivative_eq, real_inner_comm]

end Cartan.AngularResidualTraceRules
