import Cartan.Lib.ReflectedAxialLift

noncomputable section

open scoped InnerProductSpace

namespace Cartan.AxialLinkJacobian

open Cartan.Round Cartan.Axial

def stretchMap {dim : ℕ} (scale : ℝ) (direction : Space dim) : Space 7 →L[ℝ] Space (dim + 6) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun point => join ((axial point / Real.sqrt scale) • direction) (horizontal point)
      map_add' := by
        intro left right
        apply PiLp.ext
        intro idx
        refine Fin.addCases (fun pos => ?_) (fun pos => ?_) idx
        · simp [join, axial, add_div, add_mul]
        · simp [join, horizontal]
      map_smul' := by
        intro coeff point
        apply PiLp.ext
        intro idx
        refine Fin.addCases (fun pos => ?_) (fun pos => ?_) idx
        · simp [join, axial, div_eq_mul_inv, mul_assoc]
        · simp [join, horizontal] }

theorem stretch_inner {dim : ℕ} {scale : ℝ} (pos : 0 < scale) (direction : Space dim)
    (unit : ‖direction‖ = 1) (left right : Space 7) :
    ⟪stretchMap scale direction left, stretchMap scale direction right⟫_ℝ =
      ⟪left, right⟫_ℝ + (scale⁻¹ - 1) * axial left * axial right := by
  have join_pair {front back : ℕ} (fl fr : Space front) (bl br : Space back) :
      ⟪join fl bl, join fr br⟫_ℝ = ⟪fl, fr⟫_ℝ + ⟪bl, br⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    simp [join, PiLp.inner_apply]
  have split_pair : ⟪left, right⟫_ℝ = ⟪horizontal left, horizontal right⟫_ℝ + axial left * axial right := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
    simp [horizontal, axial, mul_comm]
  change ⟪join _ _, join _ _⟫_ℝ = _
  rw [join_pair, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, unit,
    split_pair]
  have root_nonzero := (Real.sqrt_pos.2 pos).ne'
  field_simp
  rw [Real.sq_sqrt pos.le]
  ring

private theorem inverse_length_deriv {scale height : ℝ} (len_pos : 0 < dilationLength scale height) :
    HasDerivAt (fun value => (dilationLength scale value)⁻¹)
      (-((scale⁻¹ - 1) * height) / dilationLength scale height ^ 3) height := by
  let coeff := scale⁻¹ - 1
  have rad_pos : 0 < 1 + coeff * height ^ 2 := Real.sqrt_pos.mp len_pos
  have poly : HasDerivAt (fun value : ℝ => 1 + coeff * value ^ 2) (coeff * (2 * height)) height := by
    simpa using (((hasDerivAt_id height).fun_pow 2).const_mul coeff).const_add 1
  have calc_deriv := (poly.sqrt rad_pos.ne').inv len_pos.ne'
  convert calc_deriv using 1
  · rfl
  · change -(coeff * height) / dilationLength scale height ^ 3 =
      -(coeff * (2 * height) / (2 * dilationLength scale height)) / dilationLength scale height ^ 2
    ring

theorem lift_first {dim : ℕ} {chart : Space 5 → Space 7} {base : Space 5}
    (diff : DifferentiableAt ℝ chart base) (scale : ℝ) (direction : Space dim)
    (len_pos : 0 < dilationLength scale (axial (chart base))) (idx : Fin 5) :
    let point := chart base
    let len := dilationLength scale (axial point)
    let vec := first chart base idx
    first (fun coord => liftPoint scale (chart coord) direction) base idx =
      len⁻¹ • stretchMap scale direction vec +
      (-((scale⁻¹ - 1) * axial point) / len ^ 3 * axial vec) • stretchMap scale direction point := by
  let height : Space 7 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 6)
  let stretched := stretchMap scale direction
  have height_diff := height.hasFDerivAt.comp base diff.hasFDerivAt
  have scalar_diff := (inverse_length_deriv len_pos).comp_hasFDerivAt base height_diff
  have vector_diff := stretched.hasFDerivAt.comp base diff.hasFDerivAt
  exact DFunLike.congr_fun (scalar_diff.smul vector_diff).fderiv (axis idx)

theorem lift_metric_entry {dim : ℕ} {chart : Space 5 → Space 7} {base : Space 5}
    (diff : DifferentiableAt ℝ chart base) {scale : ℝ} (pos : 0 < scale) (direction : Space dim)
    (unit : ‖direction‖ = 1) (pp : ⟪chart base, chart base⟫_ℝ = 1)
    (perp : ∀ idx, ⟪first chart base idx, chart base⟫_ℝ = 0)
    (len_pos : 0 < dilationLength scale (axial (chart base)))
    (len_sq : dilationLength scale (axial (chart base)) ^ 2 = 1 + (scale⁻¹ - 1) * axial (chart base) ^ 2)
    (row col : Fin 5) :
    let len := dilationLength scale (axial (chart base))
    metric (fun coord => liftPoint scale (chart coord) direction) base row col =
      len⁻¹ ^ 2 * (metric chart base row col +
        ((scale⁻¹ - 1) / len ^ 2) * axial (first chart base row) * axial (first chart base col)) := by
  let len := dilationLength scale (axial (chart base))
  let coeff := scale⁻¹ - 1
  let height := axial (chart base)
  let tangent := first chart base
  have stretched_point : ⟪stretchMap scale direction (chart base), stretchMap scale direction (chart base)⟫_ℝ = len ^ 2 := by
    rw [stretch_inner pos direction unit, pp, len_sq]
    ring
  unfold metric
  dsimp only
  rw [lift_first diff scale direction len_pos, lift_first diff scale direction len_pos]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    stretched_point, stretch_inner pos direction unit, perp,
    (real_inner_comm (first chart base col) (chart base)).trans (perp col), zero_add]
  change len⁻¹ * (len⁻¹ * (⟪tangent row, tangent col⟫_ℝ + coeff * axial (tangent row) * axial (tangent col))) +
    len⁻¹ * ((-(coeff * height) / len ^ 3 * axial (tangent row)) * (coeff * height * axial (tangent col))) +
    ((-(coeff * height) / len ^ 3 * axial (tangent col)) * (len⁻¹ * (coeff * axial (tangent row) * height)) +
      (-(coeff * height) / len ^ 3 * axial (tangent col)) * ((-(coeff * height) / len ^ 3 * axial (tangent row)) * len ^ 2)) =
    len⁻¹ ^ 2 * (⟪tangent row, tangent col⟫_ℝ + coeff / len ^ 2 * axial (tangent row) * axial (tangent col))
  change len ^ 2 = 1 + coeff * height ^ 2 at len_sq
  change 0 < len at len_pos
  field_simp [len_pos.ne']
  grind only

end Cartan.AxialLinkJacobian
