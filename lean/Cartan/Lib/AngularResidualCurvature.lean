import Cartan.Lib.AngularResidualGramRate
import Cartan.Lib.RoundFrameTangentProjection
import Cartan.Lib.NormalGraphJacobi

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff InnerProductSpace

namespace Cartan.AngularResidualCurvature

open Cartan.Round Cartan.Axial Cartan.NormalTube Cartan.AngularResidualGramRate

abbrev pole : Space 7 := axis (Fin.last 6)

def heightTangent (normal : Space 7 → Space 7) (point : Space 7) :=
  Cartan.FrameTangentProjection.project point (normal point) pole

theorem pole_inner (vector : Space 7) : ⟪pole, vector⟫_ℝ = axial vector := by
  simp [pole, axial, axis, EuclideanSpace.inner_single_left]

theorem heightTangent_eq (normal : Space 7 → Space 7) (point : Space 7) :
    heightTangent normal point = pole - axial point • point - axial (normal point) • normal point := by
  simp only [heightTangent, Cartan.FrameTangentProjection.project, pole_inner]

theorem first_axial_comp {source : Space 5 → Space 7} {base : Space 5}
    (diff : DifferentiableAt ℝ source base) (idx : Fin 5) :
    first (axial ∘ source) base idx = axial (first source base idx) := by
  let height : Space 7 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 6)
  exact first_eq_of_hasFDerivAt (height.hasFDerivAt.comp base diff.hasFDerivAt) idx

variable {carrier : Set (Space 7)} {normal : Space 7 → Space 7} {chart : Space 5 → Space 7}
  {domain : Set (Space 5)} {base : Space 5}

theorem tangentPart_pole (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    tangentPart chart base pole = heightTangent normal (chart base) := by
  apply Cartan.FrameTangentProjection.tangentPart_eq
  · change LinearIndependent ℝ ((fderiv ℝ chart base).toLinearMap ∘ axis)
    apply LinearIndependent.map' _ _ (LinearMap.ker_eq_bot.mpr (data.injective_fderiv member))
    rw [show (axis : Fin 5 → Space 5) = EuclideanSpace.basisFun (Fin 5) ℝ from
      funext fun idx => (EuclideanSpace.basisFun_apply (Fin 5) ℝ idx).symm]
    exact (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.linearIndependent
  · exact data.inner_X_X member
  · exact data.inner_N_N member
  · exact data.inner_X_N member
  · exact fun idx => data.inner_dX_X member (axis idx)
  · exact data.inner_first_N member

theorem heightTangent_norm_sq (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    ‖heightTangent normal (chart base)‖ ^ 2 = 1 - axial (chart base) ^ 2 - axial (normal (chart base)) ^ 2 := by
  have unit : ⟪pole, pole⟫_ℝ = 1 := by simp [pole, axis]
  rw [← real_inner_self_eq_norm_sq, heightTangent_eq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    unit, pole_inner, (real_inner_comm pole _).trans (pole_inner _), data.inner_X_X member, data.inner_N_N member,
    data.inner_X_N member, (real_inner_comm _ _).trans (data.inner_X_N member)]
  simp [axial, pole, axis, PiLp.sub_apply, PiLp.smul_apply]; ring

def heightDerivative {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (chart : Space 5 → Space 7) (field : Space 5 → Target) (base : Space 5) : Target :=
  ∑ idx, tangentCoeffs chart base pole idx • first field base idx

theorem heightDerivative_axial (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    heightDerivative chart (axial ∘ chart) base = 1 - axial (chart base) ^ 2 - axial (normal (chart base)) ^ 2 := by
  have eval : heightDerivative chart (axial ∘ chart) base = ⟪pole, tangentPart chart base pole⟫_ℝ := by
    simp only [heightDerivative, tangentPart, inner_sum, real_inner_smul_right, smul_eq_mul,
      first_axial_comp (data.diffX member), pole_inner]
  rw [eval, tangentPart_pole data member, heightTangent_eq]
  have unit : ⟪pole, pole⟫_ℝ = 1 := by simp [pole, axis]
  simp only [inner_sub_right, real_inner_smul_right, unit, pole_inner]; ring

theorem heightDerivative_component (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    heightDerivative chart (axial ∘ (normal ∘ chart)) base = -bending ⟨chart, base⟩ (normal (chart base)) := by
  have entries (row : Fin 5) : axial (first (normal ∘ chart) base row) =
      -∑ col, tangentCoeffs chart base pole col * secondForm chart base (normal (chart base)) row col := by
    have left : ⟪first (normal ∘ chart) base row, heightTangent normal (chart base)⟫_ℝ =
        axial (first (normal ∘ chart) base row) := by
      rw [heightTangent_eq, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        show ⟪first (normal ∘ chart) base row, chart base⟫_ℝ = 0 from data.inner_dN_X member _,
        show ⟪first (normal ∘ chart) base row, normal (chart base)⟫_ℝ = 0 from data.inner_dN_N member _]
      simp only [mul_zero, sub_zero]
      exact (real_inner_comm pole _).trans (pole_inner _)
    rw [← left, ← tangentPart_pole data member, tangentPart, inner_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro col _
    rw [real_inner_smul_right, data.inner_firstN_firstX member, real_inner_comm (second chart base row col) (normal (chart base))]
    simp [secondForm]
  simp only [heightDerivative, first_axial_comp (data.diffN member), entries, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, Finset.mul_sum, bending, mul_assoc]

theorem heightTangent_trace (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) :
    chartTrace chart (heightTangent normal ∘ chart) base = -5 * axial (chart base) +
      axial (normal (chart base)) * mean chart base (normal (chart base)) := by
  let height : Space 7 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 6)
  have center := (data.diffX member).hasFDerivAt
  have unit := (data.diffN member).hasFDerivAt
  have derivative := ((hasFDerivAt_const pole base).sub ((height.hasFDerivAt.comp base center).smul center)).sub
    ((height.hasFDerivAt.comp base unit).smul unit)
  have equal : heightTangent normal ∘ chart =
      (fun _ => pole) - (height ∘ chart) • chart - (height ∘ (normal ∘ chart)) • (normal ∘ chart) :=
    funext fun _ => heightTangent_eq _ _
  have entries (row col) : ⟪first (heightTangent normal ∘ chart) base row, first chart base col⟫_ℝ =
      -axial (chart base) * metric chart base row col +
        axial (normal (chart base)) * secondForm chart base (normal (chart base)) row col := by
    rw [equal, first_eq_of_hasFDerivAt derivative]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_left, Function.comp_apply]
    have orthX : ⟪chart base, first chart base col⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (data.inner_dX_X member _)
    have orthN : ⟪normal (chart base), first chart base col⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (data.inner_first_N member _)
    change _ = -axial (chart base) * ⟪first chart base row, first chart base col⟫_ℝ + _
    simp only [orthX, orthN, mul_zero, add_zero, zero_add]
    change 0 - axial (chart base) * ⟪first chart base row, first chart base col⟫_ℝ -
      axial (normal (chart base)) * ⟪first (normal ∘ chart) base row, first chart base col⟫_ℝ = _
    rw [data.inner_firstN_firstX member, real_inner_comm (second chart base row col) (normal (chart base))]
    dsimp only [secondForm]; ring
  have matrixEq : (Matrix.of fun row col => ⟪first (heightTangent normal ∘ chart) base row, first chart base col⟫_ℝ) =
      -axial (chart base) • metric chart base + axial (normal (chart base)) • secondForm chart base (normal (chart base)) := by
    ext row col; exact entries row col
  simp only [chartTrace, matrixEq, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.nonsing_inv_mul _ (data.metric_isUnit_det member), Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mean, shape]
  ring

end Cartan.AngularResidualCurvature
