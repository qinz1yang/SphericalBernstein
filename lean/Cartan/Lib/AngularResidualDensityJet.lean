import Cartan.Lib.AngularResidualWeight
import Cartan.Lib.AngularResidualCurvature
import Cartan.Lib.AngularForcingDensities

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace Matrix

namespace Cartan.AngularResidualDensityJet

open Cartan.Round Cartan.Axial Cartan.NormalTube Cartan.AngularResidualCurvature
open Cartan.AngularResidualGramRate Cartan.AngularResidualWeight

variable {moved : ℝ → Space 5 → Space 7} {field : Space 5 → Space 7} {base : Space 5}

private theorem tangentCoefficient_diff (jets : ∀ idx, HasDerivAt (fun time => first (moved time) base idx)
    (first field base idx) 0) (positive : 0 < (metric (moved 0) base).det) (idx : Fin 5) :
    DifferentiableAt ℝ (fun time => tangentCoeffs (moved time) base pole idx) 0 := by
  let gram := fun time => metric (moved time) base
  let rate : Square 5 := Matrix.of fun row col => ⟪first (moved 0) base row, first field base col⟫_ℝ +
    ⟪first field base row, first (moved 0) base col⟫_ℝ
  have entries (row col) : HasDerivAt (fun time => gram time row col) (rate row col) 0 :=
    (jets row).inner ℝ (jets col)
  change DifferentiableAt ℝ (fun time => ∑ col, (gram time)⁻¹ idx col * ⟪first (moved time) base col, pole⟫_ℝ) 0
  apply DifferentiableAt.fun_sum
  intro col _
  exact (hasDerivAt_inv_entry entries positive.ne'.isUnit idx col).differentiableAt.mul
    ((jets col).inner ℝ (hasDerivAt_const (0 : ℝ) pole)).differentiableAt

def fixedHeightRate (scale : ℝ) (chart field : Space 5 → Space 7) (base : Space 5) (normal : Space 7) : ℝ :=
  let height := axial (chart base)
  let component := axial normal
  compactWeight scale height component * chartTrace chart field base -
    radialFactor scale height * lengthSlope scale component *
      (height * ⟪field base, normal⟫_ℝ + ⟪heightDerivative chart field base, normal⟫_ℝ)

theorem hasDerivAt_weightedElement {surface : Set (Space 7)} {normal : Space 7 → Space 7}
    {domain : Set (Space 5)} {scale : ℝ} (data : IsNormalChart surface normal (moved 0) domain)
    (member : base ∈ domain) (heightFixed : ∀ time, axial (moved time base) = axial (moved 0 base))
    (velocity : HasDerivAt (fun time => moved time base) (field base) 0)
    (jets : ∀ idx, HasDerivAt (fun time => first (moved time) base idx) (first field base idx) 0)
    (valid : 0 < 1 - (1 - scale) * axial (normal (moved 0 base)) ^ 2) :
    HasDerivAt (fun time => weightedElement scale (moved time) base)
      (areaElement (moved 0) base * fixedHeightRate scale (moved 0) field base (normal (moved 0 base))) 0 := by
  let unit := normal (moved 0 base)
  let height := axial (moved 0 base)
  let component := axial unit
  let coeff := fun (idx : Fin 5) (time : ℝ) => tangentCoeffs (moved time) base pole idx
  let perp := fun time => pole - height • moved time base - tangentPart (moved time) base pole
  let tangentRate := ∑ idx, (coeff idx 0 • first field base idx + deriv (coeff idx) 0 • first (moved 0) base idx)
  let perpRate := (0 : Space 7) - height • field base - tangentRate
  have gramPos := Angular.metric_det_pos (data.injective_fderiv member)
  have tangentJet : HasDerivAt (fun time => tangentPart (moved time) base pole) tangentRate 0 :=
    HasDerivAt.fun_sum fun idx _ => ((tangentCoefficient_diff jets gramPos idx).hasDerivAt.smul (jets idx))
  have perpJet : HasDerivAt perp perpRate 0 :=
    ((hasDerivAt_const (0 : ℝ) pole).sub (velocity.const_smul height)).sub tangentJet
  have perpZero : perp 0 = component • unit := by
    dsimp only [perp, height, component, unit]
    rw [tangentPart_pole data member, heightTangent_eq]; abel
  have initial : ‖perp 0‖ ^ 2 = component ^ 2 := by
    rw [perpZero, norm_smul, show ‖unit‖ = 1 from data.norm_N member, mul_one, Real.norm_eq_abs, sq_abs]
  have tangentPair : ⟪tangentRate, unit⟫_ℝ = ⟪heightDerivative (moved 0) field base, unit⟫_ℝ := by
    simp only [tangentRate, heightDerivative, sum_inner, inner_add_left, real_inner_smul_left,
      coeff, unit, data.inner_first_N member, mul_zero, add_zero]
  let normalRate := -(height * ⟪field base, unit⟫_ℝ + ⟪heightDerivative (moved 0) field base, unit⟫_ℝ)
  have perpPair : ⟪perpRate, unit⟫_ℝ = normalRate := by
    simp only [perpRate, inner_sub_left, inner_zero_left, real_inner_smul_left, tangentPair, normalRate]; ring
  have square : HasDerivAt (fun time => ‖perp time‖ ^ 2) (2 * component * normalRate) 0 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    apply (perpJet.inner ℝ perpJet).congr_deriv
    rw [real_inner_comm perpRate (perp 0), perpZero, real_inner_smul_right, perpPair]; ring
  have positive : 0 < 1 - (1 - scale) * ‖perp 0‖ ^ 2 := by rwa [initial]
  have lengthJet : HasDerivAt (fun time => normalLength scale ‖perp time‖)
      (lengthSlope scale component * normalRate) 0 := by
    apply (((square.const_mul (1 - scale)).const_sub 1).sqrt positive.ne').congr_deriv
    rw [initial]; unfold lengthSlope normalLength; ring
  have areaJet := hasDerivAt_areaElement jets gramPos
  have formula (time : ℝ) : weightedElement scale (moved time) base =
      radialFactor scale height * normalLength scale ‖perp time‖ * areaElement (moved time) base := by
    simp only [weightedElement, heightFixed time, compactWeight_factor, height, perp, pole]
  rw [funext formula]
  apply ((lengthJet.const_mul (radialFactor scale height)).mul areaJet).congr_deriv
  change _ + (radialFactor scale height * normalLength scale ‖perp 0‖) * _ = _
  have initialLength : normalLength scale ‖perp 0‖ = normalLength scale component := by simp only [normalLength, initial]
  rw [initialLength]
  dsimp only [fixedHeightRate, normalRate, component, unit, height]
  rw [compactWeight_factor]; ring

end Cartan.AngularResidualDensityJet
