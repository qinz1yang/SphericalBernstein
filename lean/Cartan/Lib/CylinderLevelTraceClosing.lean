import Cartan.Lib.CylinderLevelTraceIdentity

/-!
Closing the trace identity: the Hessian trace of the lifted defining function over the
tangent space of the lifted level is `cosh² t (levelTrace + drift · ∂ₜ equation)`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

/-- The Euclidean gradient vector of a function on `Space 7`. -/
def gradVec (equation : Space 7 → ℝ) (point : Space 7) : Space 7 :=
  WithLp.toLp 2 (first equation point)

lemma fderiv_eq_inner_gradVec (equation : Space 7 → ℝ) (point w : Space 7) :
    fderiv ℝ equation point w = ⟪gradVec equation point, w⟫_ℝ := by
  have h2 := sum_inner_axis_mul (innerSL ℝ (gradVec equation point)) w
  simp only [innerSL_apply_apply] at h2
  rw [← sum_inner_axis_mul (fderiv ℝ equation point) w, ← h2]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp [gradVec, first, axis, EuclideanSpace.inner_single_right]

lemma axial_gradVec (equation : Space 7 → ℝ) (point : Space 7) :
    axial (gradVec equation point) = first equation point (Fin.last 6) := by
  simp [axial, gradVec]

@[simp] lemma horizontal_zero' : horizontal (0 : Space 7) = 0 := map_zero horizontalL
@[simp] lemma axial_zero' : axial (0 : Space 7) = 0 := map_zero axialL

lemma nonaxial_location {dim : ℕ} (t : ℝ) (θ : Space 6) (dir : Space dim) :
    nonaxial dim (location t θ dir) = (Real.cosh t)⁻¹ • θ := by
  unfold location; rw [nonaxial_join']

lemma axialPart_location {dim : ℕ} (t : ℝ) (θ : Space 6) (dir : Space dim) :
    axialPart dim (location t θ dir) = Real.tanh t • dir := by
  unfold location; rw [axialPart_join']

lemma liftTangent_location {dim : ℕ} {t : ℝ} {θ : Space 6} {dir : Space dim} (hθ : ‖θ‖ = 1)
    (hdir : ‖dir‖ = 1) : liftTangent dim t θ dir (location t θ dir) = 0 := by
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hdd : ⟪dir, dir⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hdir]; norm_num
  have hc := Real.cosh_pos t
  simp only [liftTangent, nonaxial_location, axialPart_location, inner_smul_right, hθθ, hdd,
    mul_one, smul_smul, Real.tanh_eq_sinh_div_cosh]
  rw [show (Real.cosh t)⁻¹ • θ - (Real.cosh t)⁻¹ • θ = 0 from sub_self _, smul_zero,
    show Real.sinh t / Real.cosh t - Real.sinh t * (Real.cosh t)⁻¹ = 0 by field_simp; ring]
  apply space7_ext' <;> simp

lemma liftCurvature_location {dim : ℕ} {t : ℝ} {θ : Space 6} {dir : Space dim} (hθ : ‖θ‖ = 1)
    (hdir : ‖dir‖ = 1) (ht : 0 < t) : liftCurvature dim t θ dir (location t θ dir) = 0 := by
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  have hdd : ⟪dir, dir⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hdir]; norm_num
  have hc := Real.cosh_pos t
  have hs := Real.sinh_pos_iff.2 ht
  have hth := tanh_pos_of_pos'' ht
  simp only [liftCurvature, nonaxial_location, axialPart_location, inner_smul_right, hθθ, hdd,
    mul_one, norm_smul, hθ, hdir, Real.norm_eq_abs, abs_of_pos hth, abs_of_pos (inv_pos.2 hc)]
  apply space7_ext'
  · simp only [horizontal_appendReal]
    rw [show (3 * (Real.cosh t)⁻¹ ^ 2 - (Real.cosh t)⁻¹ ^ 2) • θ - (2 * (Real.cosh t)⁻¹) •
      (Real.cosh t)⁻¹ • θ = 0 by rw [smul_smul, ← sub_smul]; ring_nf; simp]
    simp
  · simp only [axial_appendReal, Real.tanh_eq_sinh_div_cosh]
    simp
    field_simp
    ring

section Sums

variable {dim : ℕ} (θ : Space 6) (dir : Space dim)

lemma sum_beta_sq (hθ : ‖θ‖ = 1) :
    ∑ b : Fin (dim + 6), ⟪θ, nonaxial dim (axis b)⟫_ℝ ^ 2 = 1 := by
  simp only [inner_nonaxial', real_inner_comm _ (axis _)]
  rw [sum_inner_axis_sq', ← real_inner_self_eq_norm_sq, inner_join', real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hθ]
  simp

lemma sum_alpha_sq (hdir : ‖dir‖ = 1) :
    ∑ b : Fin (dim + 6), ⟪dir, axialPart dim (axis b)⟫_ℝ ^ 2 = 1 := by
  simp only [inner_axialPart', real_inner_comm _ (axis _)]
  rw [sum_inner_axis_sq', ← real_inner_self_eq_norm_sq, inner_join', real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hdir]
  simp

lemma sum_alpha_beta :
    ∑ b : Fin (dim + 6), ⟪dir, axialPart dim (axis b)⟫_ℝ * ⟪θ, nonaxial dim (axis b)⟫_ℝ = 0 := by
  simp only [inner_nonaxial', inner_axialPart', real_inner_comm _ (axis _)]
  rw [sum_inner_axis_inner', inner_join']
  simp

lemma sum_beta_inner (g : Space 6) :
    ∑ b : Fin (dim + 6), ⟪θ, nonaxial dim (axis b)⟫_ℝ * ⟪g, nonaxial dim (axis b)⟫_ℝ = ⟪θ, g⟫_ℝ := by
  simp only [inner_nonaxial', real_inner_comm _ (axis _)]
  rw [sum_inner_axis_inner', inner_join']
  simp

end Sums

/-- The pairing of the gradient with the curvature term. -/
lemma fderiv_liftCurvature {dim : ℕ} (equation : Space 7 → ℝ) (point : Space 7) (t : ℝ)
    (θ : Space 6) (dir : Space dim) (v : Space (dim + 6)) :
    fderiv ℝ equation point (liftCurvature dim t θ dir v) =
      Real.cosh t ^ 2 * ((3 * ⟪θ, nonaxial dim v⟫_ℝ ^ 2 - ‖nonaxial dim v‖ ^ 2) *
          ⟪horizontal (gradVec equation point), θ⟫_ℝ -
        2 * ⟪θ, nonaxial dim v⟫_ℝ * ⟪horizontal (gradVec equation point), nonaxial dim v⟫_ℝ) +
      first equation point (Fin.last 6) *
        (Real.cosh t / Real.sinh t * ‖axialPart dim v‖ ^ 2
          + (-(Real.cosh t / Real.sinh t) - Real.sinh t / Real.cosh t) *
            ⟪dir, axialPart dim v⟫_ℝ ^ 2
          + (-2 * Real.cosh t + 2 * Real.sinh t ^ 2 / Real.cosh t) *
            (⟪dir, axialPart dim v⟫_ℝ * ⟪θ, nonaxial dim v⟫_ℝ)
          + (3 * Real.sinh t * Real.cosh t - Real.sinh t ^ 3 / Real.cosh t) *
            ⟪θ, nonaxial dim v⟫_ℝ ^ 2
          + (-(Real.sinh t * Real.cosh t)) * ‖nonaxial dim v‖ ^ 2) := by
  rw [fderiv_eq_inner_gradVec, inner_space7, liftCurvature, horizontal_appendReal,
    axial_appendReal, axial_gradVec]
  simp only [inner_smul_right, inner_sub_right]
  ring

end Cartan.Cylinder
