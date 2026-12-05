import Cartan.Lib.CylinderLiftCoordinates
import Cartan.Lib.RoundConstraintJets

noncomputable section

open Filter
open scoped InnerProductSpace ContDiff Topology

namespace Cartan.GaussianAffineSection

open Cartan.Round Cartan.Cylinder

variable {dim : ℕ} {Source Target : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] {base : Space dim}

private theorem locally_diff {field : Space dim → Source} (smooth : ContDiffAt ℝ ∞ field base) :
    ∀ᶠ coord in 𝓝 base, DifferentiableAt ℝ field coord :=
  ((smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ regular =>
    regular.differentiableAt_one

private theorem linear_first (proj : Source →L[ℝ] Target) {field : Space dim → Source}
    (diff : DifferentiableAt ℝ field base) (idx : Fin dim) :
    first (fun coord => proj (field coord)) base idx = proj (first field base idx) :=
  DFunLike.congr_fun (proj.hasFDerivAt.comp base diff.hasFDerivAt).fderiv (axis idx)

private theorem linear_second (proj : Source →L[ℝ] Target) {field : Space dim → Source}
    (smooth : ContDiffAt ℝ ∞ field base) (row col : Fin dim) :
    second (fun coord => proj (field coord)) base row col = proj (second field base row col) := by
  have eqn : (fun coord => first (fun pos => proj (field pos)) coord col) =ᶠ[𝓝 base]
      fun coord => proj (first field coord col) := (locally_diff smooth).mono fun _ diff => linear_first proj diff col
  exact (DFunLike.congr_fun (eqn.fderiv_eq (𝕜 := ℝ)) (axis row)).trans
    (linear_first proj (first_differentiableAt smooth col) row)

private theorem scaled_first {weight : Space dim → ℝ} {field : Space dim → Source}
    (dw : DifferentiableAt ℝ weight base) (df : DifferentiableAt ℝ field base) (idx : Fin dim) :
    first (fun coord => weight coord • field coord) base idx =
      weight base • first field base idx + first weight base idx • field base :=
  DFunLike.congr_fun (dw.hasFDerivAt.smul df.hasFDerivAt).fderiv (axis idx)

private theorem scaled_second {weight : Space dim → ℝ} {field : Space dim → Source}
    (sw : ContDiffAt ℝ ∞ weight base) (sf : ContDiffAt ℝ ∞ field base) (row col : Fin dim) :
    second (fun coord => weight coord • field coord) base row col =
      (weight base • second field base row col + first weight base row • first field base col) +
      (first weight base col • first field base row + second weight base row col • field base) := by
  have eqn : (fun coord => first (fun pos => weight pos • field pos) coord col) =ᶠ[𝓝 base]
      fun coord => weight coord • first field coord col + first weight coord col • field coord := by
    filter_upwards [locally_diff sw, locally_diff sf] with coord dw df using scaled_first dw df col
  have deriv := ((sw.differentiableAt (by simp)).hasFDerivAt.smul
      (first_differentiableAt sf col).hasFDerivAt).add
    ((first_differentiableAt sw col).hasFDerivAt.smul (sf.differentiableAt (by simp)).hasFDerivAt)
  rw [second, first, eqn.fderiv_eq]
  exact DFunLike.congr_fun deriv.fderiv (axis row)

private theorem constant_jets {field : Space dim → ℝ} {value : ℝ}
    (agree : field =ᶠ[𝓝 base] fun _ => value) :
    (∀ idx, first field base idx = 0) ∧ ∀ row col, second field base row col = 0 := by
  constructor
  · intro idx
    simp [first, agree.fderiv_eq]
  · intro row col
    have zero : (fun coord => first field coord col) =ᶠ[𝓝 base] fun _ => (0 : ℝ) := by
      filter_upwards [agree.fderiv (𝕜 := ℝ)] with coord eqn
      simp [first, eqn]
    change (fderiv ℝ (fun coord => first field coord col) base) (axis row) = 0
    rw [zero.fderiv_eq]
    simp

def sectionChart (constant : ℝ) (chart : Space dim → Space 7) (coord : Space dim) : Space 6 :=
  (constant / axial (chart coord)) • horizontal (chart coord)

theorem section_jet_data {chart : Space dim → Space 7} {normal : Space 7}
    (smooth : ContDiffAt ℝ ∞ chart base) (constant : ℝ) (height_ne : axial (chart base) ≠ 0)
    (pp : ⟪chart base, chart base⟫_ℝ = 1) (tp : ∀ idx, ⟪first chart base idx, chart base⟫_ℝ = 0)
    (pn : ⟪chart base, normal⟫_ℝ = 0) (tn : ∀ idx, ⟪first chart base idx, normal⟫_ℝ = 0) :
    let scale := constant / axial (chart base)
    let target := sectionChart constant chart
    (∀ idx, ⟪first target base idx, horizontal normal⟫_ℝ = 0) ∧
    (∀ row col, secondForm target base (horizontal normal) row col = scale * secondForm chart base normal row col) ∧
    (∀ row col, metric target base row col = scale ^ 2 * (metric chart base row col +
      (axial (chart base) ^ 2)⁻¹ * (axial (first chart base row) * axial (first chart base col)))) := by
  let height := fun coord => axial (chart coord)
  let weight := fun coord => constant / height coord
  let full := fun coord => weight coord • chart coord
  have sh : ContDiffAt ℝ ∞ height base := axialCLM.contDiff.contDiffAt.comp base smooth
  have sw : ContDiffAt ℝ ∞ weight base := contDiffAt_const.div sh height_ne
  have sf : ContDiffAt ℝ ∞ full base := sw.smul smooth
  have full_height : (fun coord => axialCLM (full coord)) =ᶠ[𝓝 base] fun _ => constant := by
    filter_upwards [sh.continuousAt.eventually_ne height_ne] with coord hy
    change constant / height coord * height coord = constant
    exact div_mul_cancel₀ _ hy
  obtain ⟨zeroFirst, zeroSecond⟩ := constant_jets full_height
  have axial_first (idx) : axial (first full base idx) = 0 :=
    (linear_first axialCLM (sf.differentiableAt (by simp)) idx).symm.trans (zeroFirst idx)
  have axial_second (row col) : axial (second full base row col) = 0 :=
    (linear_second axialCLM sf row col).symm.trans (zeroSecond row col)
  have horizontal_pair (left right : Space 7) (zero : axial left = 0) :
      ⟪horizontal left, horizontal right⟫_ℝ = ⟪left, right⟫_ℝ := by
    rw [inner_horizontal_axial left right, zero, zero_mul, add_zero]
  have target_first (idx) : first (sectionChart constant chart) base idx = horizontal (first full base idx) :=
    linear_first horizontalCLM (sf.differentiableAt (by simp)) idx
  have target_second (row col) : second (sectionChart constant chart) base row col = horizontal (second full base row col) :=
    linear_second horizontalCLM sf row col
  have full_first (idx) := scaled_first (sw.differentiableAt (by simp)) (smooth.differentiableAt (by simp)) idx
  have weight_first (idx) : first weight base idx = -(weight base * axial (first chart base idx)) / height base := by
    apply (eq_div_iff height_ne).2
    have zero := axial_first idx
    change axialCLM (first (fun coord => weight coord • chart coord) base idx) = 0 at zero
    rw [full_first, map_add, map_smul, map_smul] at zero
    change weight base * axial (first chart base idx) + first weight base idx * height base = 0 at zero
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    rw [target_first, horizontal_pair _ _ (axial_first idx)]
    change ⟪first (fun coord => weight coord • chart coord) base idx, normal⟫_ℝ = 0
    simp only [full_first, inner_add_left, real_inner_smul_left, tn, pn, mul_zero, add_zero]
  · intro row col
    unfold secondForm
    rw [target_second, horizontal_pair _ _ (axial_second row col)]
    change ⟪second (fun coord => weight coord • chart coord) base row col, normal⟫_ℝ = _
    simp only [scaled_second sw smooth, inner_add_left, real_inner_smul_left, tn, pn, mul_zero, add_zero]
    rfl
  · intro row col
    unfold metric
    rw [target_first, target_first, horizontal_pair _ _ (axial_first row)]
    change ⟪first (fun coord => weight coord • chart coord) base row,
      first (fun coord => weight coord • chart coord) base col⟫_ℝ = weight base ^ 2 *
        (⟪first chart base row, first chart base col⟫_ℝ + (height base ^ 2)⁻¹ * _)
    simp only [full_first, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      tp, (real_inner_comm (first chart base col) (chart base)).trans (tp col), pp, weight_first]
    field_simp [show height base ≠ 0 from height_ne] <;> ring

end Cartan.GaussianAffineSection
