import Cartan.Lib.AxialCollapseJets
import Cartan.Lib.RoundAmbientTraceContraction

noncomputable section

open Cartan.Round Cartan.PatchTrace
open scoped InnerProductSpace

namespace Cartan.AxialStretch

variable {dim : ℕ}

private theorem front_frontAxis (idx : Fin dim) : front dim (axis (Fin.castAdd 6 idx)) = axis idx := by
  apply PiLp.ext
  intro col
  change (axis (Fin.castAdd 6 idx)) (Fin.castAdd 6 col) = (axis idx) col
  simp [axis]

private theorem front_backAxis (idx : Fin 6) : front dim (axis (Fin.natAdd dim idx)) = 0 := by
  apply PiLp.ext
  intro col
  change (axis (Fin.natAdd dim idx)) (Fin.castAdd 6 col) = 0
  simp [axis]
  intro eqn
  have bad := congrArg Fin.val eqn
  simp at bad
  omega

private theorem back_frontAxis (idx : Fin dim) : back dim (axis (Fin.castAdd 6 idx)) = 0 := by
  apply PiLp.ext
  intro col
  change (axis (Fin.castAdd 6 idx)) (Fin.natAdd dim col) = 0
  simp [axis]
  intro eqn
  have bad := congrArg Fin.val eqn
  simp at bad
  omega

private theorem back_backAxis (idx : Fin 6) : back dim (axis (Fin.natAdd dim idx)) = axis idx := by
  apply PiLp.ext
  intro col
  change (axis (Fin.natAdd dim idx)) (Fin.natAdd dim col) = (axis idx) col
  simp [axis]

private theorem include_axis (idx : Fin 6) : includeHorizontal (axis idx) = axis idx.castSucc := by
  apply ext_inner_right ℝ
  intro vec
  rw [inner_horizontal_left]
  simp [axis, EuclideanSpace.inner_single_left, horizontal]

private theorem coordinate_square_sum (direction : Space dim) (unit : ‖direction‖ = 1) :
    ∑ idx, direction idx ^ 2 = 1 := by
  simpa only [EuclideanSpace.real_norm_sq_eq] using congrArg (fun val : ℝ => val ^ 2) unit |>.trans (one_pow 2)

theorem collapse_trace {scale : ℝ} (pos : 0 < scale) {direction : Space dim} (unit : ‖direction‖ = 1)
    (form : LinearMap.BilinForm ℝ (Space 7)) :
    ambientTrace (form.compl₁₂ (collapseLinear scale direction).toLinearMap (collapseLinear scale direction).toLinearMap) =
      ambientTrace form - (1 - scale) * form axialAxis axialAxis := by
  have leftEntry (idx : Fin dim) : collapseLinear scale direction (axis (Fin.castAdd 6 idx)) =
      (Real.sqrt scale * direction idx) • axialAxis := by
    rw [collapseLinear_apply, front_frontAxis, back_frontAxis, map_zero, zero_add]
    simp [axis, EuclideanSpace.inner_single_right]
  have rightEntry (idx : Fin 6) : collapseLinear scale direction (axis (Fin.natAdd dim idx)) = axis idx.castSucc := by
    simp [collapseLinear_apply, back_backAxis, front_backAxis, include_axis]
  have scalar (idx : Fin dim) : Real.sqrt scale * direction idx * (Real.sqrt scale * direction idx * form axialAxis axialAxis) =
      direction idx ^ 2 * (scale * form axialAxis axialAxis) := by
    linear_combination direction idx ^ 2 * form axialAxis axialAxis * Real.sq_sqrt pos.le
  unfold ambientTrace
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc (n := 6)]
  simp only [LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe, leftEntry, rightEntry, map_smul,
    LinearMap.smul_apply, smul_eq_mul, scalar, ← Finset.sum_mul, coordinate_square_sum direction unit]
  change _ = _ + form axialAxis axialAxis - _
  ring

theorem orbit_trace {direction : Space dim} (unit : ‖direction‖ = 1) :
    ambientTrace (orbitForm direction) = (dim : ℝ) - 1 := by
  rw [ambientTrace, Fin.sum_univ_add]
  simp only [orbitForm_apply, front_frontAxis, front_backAxis, inner_zero_right,
    mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
  have diag (idx : Fin dim) : ⟪axis idx, axis idx⟫_ℝ = 1 := by
    simp [axis]
  have coord (idx : Fin dim) : ⟪direction, axis idx⟫_ℝ = direction idx := by simp [axis, EuclideanSpace.inner_single_right]
  simp only [diag, coord, ← sq, Finset.sum_sub_distrib, coordinate_square_sum direction unit]
  simp

theorem orbit_zero {direction : Space dim} (unit : ‖direction‖ = 1) {vec : Space (dim + 6)} {value : ℝ}
    (parallel : front dim vec = value • direction) : orbitForm direction vec vec = 0 := by
  rw [orbitForm_apply, parallel, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, unit]
  ring

theorem ambientTrace_combination {amb : ℕ} (firstForm secondForm : LinearMap.BilinForm ℝ (Space amb))
    (coeff weight : ℝ) : ambientTrace (coeff • firstForm - weight • secondForm) =
      coeff * ambientTrace firstForm - weight * ambientTrace secondForm := by
  simp only [ambientTrace, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]

end Cartan.AxialStretch
