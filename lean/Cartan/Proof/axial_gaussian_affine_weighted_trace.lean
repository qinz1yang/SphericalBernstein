import Cartan.Spec.axial_gaussian_affine_weighted_trace
import Cartan.Lib.GaussianAffineSectionJets
import Cartan.Lib.GaussianAffineSectionMetric
import Cartan.Lib.AxialLinkGramUpdate
import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.RoundNormalPatchShell
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.NormalGraphJets

noncomputable section

open Filter Metric
open scoped InnerProductSpace ContDiff Topology Matrix

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.GaussianAffineSection Cartan.Cylinder

theorem axial_gaussian_affine_weighted_trace : Cartan.Spec.axial_gaussian_affine_weighted_trace := by
  intro surface point positive patch atPatch normal atNormal
  have base_eq := atPatch.1
  subst point
  let center := patch.chart patch.base
  let height := axial center
  let component := axial normal
  let length := Real.sqrt (1 - component ^ 2)
  let root := Real.sqrt 3
  let scale := root / height
  let target := sectionChart root patch.chart
  let nu := length⁻¹ • horizontal normal
  let gram := metric patch.chart patch.base
  let heights := fun idx => axial (first patch.chart patch.base idx)
  let coeff := gram⁻¹ *ᵥ heights
  let form := secondForm patch.chart patch.base normal
  have height_pos : 0 < height := positive.2
  have root_pos : 0 < root := Real.sqrt_pos.2 (by norm_num)
  have root_sq : root ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have sphere_norm : ∀ᶠ coord in 𝓝 patch.base, ‖patch.chart coord‖ = 1 := by
    filter_upwards [atPatch.locally_mem] with coord hc
    obtain ⟨spherePoint, _, eqn⟩ := hc
    rw [← eqn]
    exact mem_sphere_zero_iff_norm.mp spherePoint.property
  have pp : ⟪center, center⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, sphere_norm.self_of_nhds, one_pow]
  have nn : ⟪normal, normal⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, atNormal.1, one_pow]
  have tp (idx) : ⟪first patch.chart patch.base idx, center⟫_ℝ = 0 :=
    tangent_orthogonal_to_radius (atPatch.smoothAt.differentiableAt (by simp)) sphere_norm (axis idx)
  have splitNormal := inner_horizontal_axial normal normal
  rw [nn, real_inner_self_eq_norm_sq] at splitNormal
  have horiz_sq : ‖horizontal normal‖ ^ 2 = 1 - component ^ 2 := by
    dsimp only [component]
    linarith only [splitNormal, pow_two (axial normal)]
  have horiz_pair : ⟪horizontal center, horizontal normal⟫_ℝ = -(height * component) := by
    have obs := inner_horizontal_axial center normal
    rw [atNormal.2.1] at obs
    exact eq_neg_of_add_eq_zero_left obs.symm
  have length_norm : length = ‖horizontal normal‖ := by
    change Real.sqrt (1 - component ^ 2) = _
    rw [← horiz_sq, Real.sqrt_sq (norm_nonneg _)]
  have length_pos : 0 < length := by
    rw [length_norm, norm_pos_iff]
    intro zero
    rw [zero, inner_zero_right] at horiz_pair
    have component_zero : component = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp horiz_pair.symm)).resolve_left height_pos.ne'
    rw [zero, component_zero] at horiz_sq
    norm_num at horiz_sq
  have length_sq : length ^ 2 = 1 - component ^ 2 := by rw [length_norm, horiz_sq]
  obtain ⟨perp, second_eq, metric_eq⟩ := section_jet_data atPatch.smoothAt root height_pos.ne' pp tp
    atNormal.2.1 atNormal.2.2
  change 0 < length ∧ ‖nu‖ = 1 ∧ (∀ idx, ⟪first target patch.base idx, nu⟫_ℝ = 0) ∧
    mean target patch.base nu + ⟪target patch.base, nu⟫_ℝ = height / (root * length) * forceAt 0 patch normal
  refine ⟨length_pos, ?_, ?_, ?_⟩
  · simp only [nu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr length_pos), ← length_norm,
      inv_mul_cancel₀ length_pos.ne']
  · intro idx
    change ⟪first (sectionChart root patch.chart) patch.base idx, length⁻¹ • horizontal normal⟫_ℝ = 0
    rw [real_inner_smul_right, perp, mul_zero]
  have gram_pos : 0 < gram.det := Cartan.Angular.metric_det_pos atPatch.derivative_injective
  have independent : LinearIndependent ℝ (first patch.chart patch.base) :=
    Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) gram_pos.ne'
  have sum_eq : (∑ row, ∑ col, gram⁻¹ row col * (heights col * heights row)) =
      1 - height ^ 2 - component ^ 2 :=
    Cartan.AxialLinkJacobian.axial_gram_contraction _ center normal independent pp nn atNormal.2.1 tp atNormal.2.2
  have dot_eq : heights ⬝ᵥ (gram⁻¹ *ᵥ heights) = length ^ 2 - height ^ 2 := by
    calc
      _ = ∑ row, ∑ col, gram⁻¹ row col * (heights col * heights row) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun col _ => by ring
      _ = _ := by rw [sum_eq, length_sq]; ring
  have inv_eq : (metric target patch.base)⁻¹ =
      (scale ^ 2)⁻¹ • (gram⁻¹ - (length ^ 2)⁻¹ • Matrix.vecMulVec coeff coeff) := by
    have metric_mat : metric target patch.base = scale ^ 2 •
        (gram + (height ^ 2)⁻¹ • Matrix.vecMulVec heights heights) := by
      ext row col
      exact metric_eq row col
    rw [metric_mat]
    exact scaled_update_inverse gram heights (Cartan.NormalTube.metric_transpose _ _)
      (isUnit_iff_ne_zero.mpr gram_pos.ne') height_pos.ne' length_pos.ne' (div_pos root_pos height_pos).ne' dot_eq
  have form_eq : secondForm target patch.base nu = (length⁻¹ * scale) • form := by
    ext row col
    change ⟪second target patch.base row col, length⁻¹ • horizontal normal⟫_ℝ =
      (length⁻¹ * scale) * form row col
    rw [real_inner_smul_right]
    change length⁻¹ * secondForm (sectionChart root patch.chart) patch.base (horizontal normal) row col = _
    rw [second_eq]
    exact (mul_assoc _ _ _).symm
  have coeff_eq : tangentCoeffs patch.chart patch.base (axis (Fin.last 6)) = coeff := by
    have coord (idx) : ⟪first patch.chart patch.base idx, axis (Fin.last 6)⟫_ℝ = heights idx := by
      simp [axis, heights, axial, EuclideanSpace.inner_single_right]
    unfold tangentCoeffs
    simp only [coord]
    rfl
  have bend_eq : bending patch normal = ∑ row, ∑ col, coeff row * coeff col * form row col := by
    unfold bending
    rw [coeff_eq]
  have trace_eq : mean target patch.base nu = ( (scale ^ 2)⁻¹ * (length⁻¹ * scale)) *
      (mean patch.chart patch.base normal - (length ^ 2)⁻¹ * bending patch normal) := by
    unfold mean shape
    rw [inv_eq, form_eq, scaled_trace_contraction, bend_eq]
  have position_eq : ⟪target patch.base, nu⟫_ℝ = -(root * component) / length := by
    change ⟪(root / height) • horizontal center, length⁻¹ • horizontal normal⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, horiz_pair]
    field_simp [height_pos.ne', length_pos.ne'] <;> ring
  have force_eq : forceAt 0 patch normal = mean patch.chart patch.base normal -
      (length ^ 2)⁻¹ * bending patch normal - 3 * component / height := by
    simp only [forceAt, sub_zero, one_mul, one_div, length_sq, component, height, center]
  have factor_eq : (scale ^ 2)⁻¹ * (length⁻¹ * scale) = height / (root * length) := by
    dsimp only [scale]
    field_simp [height_pos.ne', length_pos.ne', root_pos.ne']
  have drift_eq : -(root * component) / length = height / (root * length) * -(3 * component / height) := by
    calc
      _ = height / (root * length) * -(root ^ 2 * component / height) := by
        field_simp [height_pos.ne', length_pos.ne', root_pos.ne'] <;> ring
      _ = _ := by rw [root_sq]
  rw [trace_eq, position_eq, force_eq, factor_eq, drift_eq]
  ring

end Cartan.Proof
