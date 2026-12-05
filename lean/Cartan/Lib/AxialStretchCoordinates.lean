import Cartan.Lib.ReflectedAxialLift
import Cartan.Lib.CylinderLevelGradientCoordinates
import Cartan.Lib.PolarSectionCoordinateBlocks

noncomputable section

open Cartan.Round Cartan.Axial
open scoped InnerProductSpace

namespace Cartan.AxialStretch

variable {dim : ℕ}

def front (dim : ℕ) : Space (dim + 6) →L[ℝ] Space dim :=
  LinearMap.toContinuousLinearMap
    { toFun := fun vec => (Cartan.split dim 6 vec).fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def back (dim : ℕ) : Space (dim + 6) →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := nonaxial dim, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem front_join (vec : Space dim) (tail : Space 6) : front dim (join vec tail) = vec :=
  congrArg (fun both : WithLp 2 (Space dim × Space 6) => both.fst) (Polar.split_join_vectors vec tail)

theorem back_join (vec : Space dim) (tail : Space 6) : back dim (join vec tail) = tail :=
  congrArg (fun both : WithLp 2 (Space dim × Space 6) => both.snd) (Polar.split_join_vectors vec tail)

theorem inner_join_right (vec : Space (dim + 6)) (fiber : Space dim) (tail : Space 6) :
    ⟪vec, join fiber tail⟫_ℝ = ⟪front dim vec, fiber⟫_ℝ + ⟪back dim vec, tail⟫_ℝ := by
  rw [← (Cartan.split dim 6).inner_map_map, Polar.split_join_vectors]
  rfl

abbrev axialAxis := axis (Fin.last 6)

theorem inner_axialAxis (vec : Space 7) : ⟪vec, axialAxis⟫_ℝ = axial vec := by
  simp [axialAxis, axis, axial, EuclideanSpace.inner_single_right]

def includeHorizontal : Space 6 →L[ℝ] Space 7 := Cylinder.horizontalMap.adjoint

theorem axialAxis_inner (vec : Space 7) : ⟪axialAxis, vec⟫_ℝ = axial vec :=
  (real_inner_comm ..).trans (inner_axialAxis vec)

theorem inner_horizontal_left (vec : Space 6) (other : Space 7) :
    ⟪includeHorizontal vec, other⟫_ℝ = ⟪vec, horizontal other⟫_ℝ :=
  Cylinder.horizontalMap.adjoint_inner_left _ _

theorem inner_source (left right : Space 7) : ⟪left, right⟫_ℝ =
    ⟪horizontal left, horizontal right⟫_ℝ + axial left * axial right := by
  simp only [PiLp.inner_apply, Real.inner_apply, axial, horizontal, Fin.sum_univ_castSucc (n := 6)]

theorem source_split (vec : Space 7) : includeHorizontal (horizontal vec) + axial vec • axialAxis = vec := by
  apply ext_inner_right ℝ
  intro other
  rw [inner_add_left, inner_horizontal_left, real_inner_smul_left, axialAxis_inner, inner_source vec other]

theorem parameter_bounds (hdim : 4 ≤ dim) : 0 < parameter dim ∧ parameter dim ≤ 1 ∧
    ((dim : ℝ) - 1) * parameter dim = 3 := by
  have hd : (4 : ℝ) ≤ dim := by exact_mod_cast hdim
  have hd' : 0 < (dim : ℝ) - 1 := by linarith
  exact ⟨div_pos (by norm_num) hd', (div_le_one hd').2 (by linarith), by unfold parameter; field_simp⟩

theorem dilation_pos {scale : ℝ} (pos : 0 < scale) (small : scale ≤ 1) (height : ℝ) :
    0 < dilationLength scale height := by
  have : 0 ≤ scale⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ pos).mpr small)
  exact Real.sqrt_pos.mpr (by positivity)

theorem normal_radicand {scale : ℝ} (pos : 0 < scale) {normal : Space 7} (unit : ‖normal‖ = 1) :
    0 < 1 - (1 - scale) * axial normal ^ 2 := by
  have normSplit := inner_source normal normal
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, unit] at normSplit
  by_cases zero : axial normal = 0
  · simp [zero]
  · nlinarith [mul_pos pos (sq_pos_of_ne_zero zero), sq_nonneg ‖horizontal normal‖]

theorem normal_pos {scale : ℝ} (pos : 0 < scale) {normal : Space 7} (unit : ‖normal‖ = 1) :
    0 < normalLength scale (axial normal) := Real.sqrt_pos.mpr (normal_radicand pos unit)

theorem liftNormal_unit {scale : ℝ} (pos : 0 < scale) {normal : Space 7} (unit : ‖normal‖ = 1)
    {direction : Space dim} (sphere : ‖direction‖ = 1) : ‖liftNormal scale normal direction‖ = 1 := by
  let raw := join ((Real.sqrt scale * axial normal) • direction) (horizontal normal)
  have normSplit := inner_source normal normal
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, unit] at normSplit
  have rawSq : ‖raw‖ ^ 2 = 1 - (1 - scale) * axial normal ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_join_right, front_join, back_join,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sphere]
    nlinarith [Real.sq_sqrt pos.le, congrArg (fun val : ℝ => val * axial normal ^ 2) (Real.sq_sqrt pos.le)]
  have rawNorm : ‖raw‖ = normalLength scale (axial normal) := by
    rw [normalLength, ← rawSq, Real.sqrt_sq (norm_nonneg _)]
  change ‖(normalLength scale (axial normal))⁻¹ • raw‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (normal_pos pos unit)), rawNorm,
    inv_mul_cancel₀ (normal_pos pos unit).ne']

def collapse (dim : ℕ) (scale : ℝ) (vec : Space (dim + 6)) : Space 7 :=
  includeHorizontal (back dim vec) + (Real.sqrt scale * ‖front dim vec‖) • axialAxis

def collapseLinear (scale : ℝ) (direction : Space dim) : Space (dim + 6) →L[ℝ] Space 7 :=
  includeHorizontal.comp (back dim) + (Real.sqrt scale • ((innerSL ℝ direction).comp (front dim))).smulRight axialAxis

theorem collapseLinear_apply (scale : ℝ) (direction : Space dim) (vec : Space (dim + 6)) :
    collapseLinear scale direction vec =
      includeHorizontal (back dim vec) + (Real.sqrt scale * ⟪direction, front dim vec⟫_ℝ) • axialAxis := rfl

theorem collapseLinear_normal (scale : ℝ) (direction : Space dim) (normal : Space 7) (vec : Space (dim + 6)) :
    ⟪collapseLinear scale direction vec, normal⟫_ℝ =
      ⟪vec, join ((Real.sqrt scale * axial normal) • direction) (horizontal normal)⟫_ℝ := by
  rw [collapseLinear_apply, inner_add_left, inner_horizontal_left, real_inner_smul_left, axialAxis_inner,
    inner_join_right, real_inner_smul_right, real_inner_comm direction (front dim vec)]
  ring

theorem collapse_liftPoint {scale : ℝ} (pos : 0 < scale) (small : scale ≤ 1)
    {point : Space 7} (nonneg : 0 ≤ axial point) {direction : Space dim} (unit : ‖direction‖ = 1) :
    collapse dim scale (liftPoint scale point direction) = (dilationLength scale (axial point))⁻¹ • point := by
  have root := Real.sqrt_pos.mpr pos
  have lengthPos := dilation_pos pos small (axial point)
  simp only [collapse, liftPoint, map_smul, front_join, back_join, norm_smul, unit,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr lengthPos), abs_of_nonneg (div_nonneg nonneg root.le)]
  conv_rhs => arg 2; rw [← source_split point]
  rw [smul_add, smul_smul]
  congr 2
  field_simp

theorem collapseLinear_liftPoint {scale : ℝ} (pos : 0 < scale) (point : Space 7)
    {direction : Space dim} (unit : ‖direction‖ = 1) :
    collapseLinear scale direction (liftPoint scale point direction) = (dilationLength scale (axial point))⁻¹ • point := by
  rw [liftPoint, map_smul, collapseLinear_apply, front_join, back_join, real_inner_smul_right,
    real_inner_self_eq_norm_sq, unit, one_pow, mul_one,
    show Real.sqrt scale * (axial point / Real.sqrt scale) = axial point by field_simp [(Real.sqrt_pos.mpr pos).ne'], source_split]

theorem collapseLinear_liftNormal {scale : ℝ} (pos : 0 < scale) (normal : Space 7)
    {direction : Space dim} (unit : ‖direction‖ = 1) :
    collapseLinear scale direction (liftNormal scale normal direction) =
      (normalLength scale (axial normal))⁻¹ • (normal - ((1 - scale) * axial normal) • axialAxis) := by
  rw [liftNormal, map_smul, collapseLinear_apply, front_join, back_join, real_inner_smul_right,
    real_inner_self_eq_norm_sq, unit, one_pow, mul_one, ← mul_assoc, ← sq, Real.sq_sqrt pos.le]
  conv_rhs => arg 2; arg 1; rw [← source_split normal]
  congr 1
  rw [add_sub_assoc, ← sub_smul, show axial normal - (1 - scale) * axial normal = scale * axial normal by ring]

end Cartan.AxialStretch
