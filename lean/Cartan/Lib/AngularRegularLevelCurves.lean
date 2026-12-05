import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.RegularLevelTestCurves

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Cartan.AngularCylinder

variable {size : ℕ} {level : Point size → ℝ} {point : Point size}

theorem regularLevel_pairing_smul_left (scale : ℝ) (left right : Point size) :
    pairing (scale • left) right = scale * pairing left right := by
  simp [pairing, real_inner_smul_left, mul_add, mul_assoc]

theorem regularLevel_pairing_sub_left (left other right : Point size) :
    pairing (left - other) right = pairing left right - pairing other right := by
  simp [pairing, inner_sub_left, sub_mul]
  ring

theorem regularLevel_pairing_comm (left right : Point size) : pairing left right = pairing right left := by
  simp [pairing, mul_comm, real_inner_comm]

theorem regularLevel_pairing_self_eq_zero {vec : Point size} (zero : pairing vec vec = 0) : vec = 0 := by
  rw [pairing, real_inner_self_eq_norm_sq] at zero
  have time : vec.1 = 0 := by nlinarith [sq_nonneg ‖vec.2‖]
  have space : ‖vec.2‖ = 0 := by nlinarith [sq_nonneg vec.1]
  exact Prod.ext time (norm_eq_zero.mp space)

theorem regularLevel_length_ne_zero {graph : LevelGraph size} (positive : graph.positivePairing point) :
    length (grad graph.defining point) ≠ 0 := by
  intro zero
  simp [LevelGraph.positivePairing, unitNormal, zero, pairing] at positive

theorem regularLevel_sq_length (vec : Point size) : length vec ^ 2 = pairing vec vec := by
  apply Real.sq_sqrt
  change 0 ≤ vec.1 * vec.1 + inner ℝ vec.2 vec.2
  exact add_nonneg (mul_self_nonneg _) (real_inner_self_nonneg)

theorem regularLevel_normal_pairing (nonzero : length (grad level point) ≠ 0) :
    pairing (unitNormal level point) (unitNormal level point) = 1 := by
  rw [unitNormal, regularLevel_pairing_smul_left, regularLevel_pairing_comm,
    regularLevel_pairing_smul_left, ← regularLevel_sq_length]
  field_simp

theorem regularLevel_projection_tangent (unit : ‖point.2‖ = 1) (nonzero : length (grad level point) ≠ 0)
    (vec : Point size) : inner ℝ point.2 (levelProjection level point vec).2 = 0 ∧
      pairing (levelProjection level point vec) (unitNormal level point) = 0 := by
  have radial : inner ℝ point.2 point.2 = 1 := by simp [unit]
  have gradRadial : inner ℝ point.2 (grad level point).2 = 0 :=
    (real_inner_comm _ _).trans (grad_radial_inner radial)
  constructor
  · simp [levelProjection, tangent, unitNormal, inner_sub_right, real_inner_smul_right, unit, gradRadial]
  · simp [levelProjection, regularLevel_pairing_sub_left, regularLevel_pairing_smul_left,
      regularLevel_normal_pairing nonzero]

theorem regularCylinderLevelCurve {graph : LevelGraph size} (member : point ∈ graph.carrier)
    (nonzero : length (grad graph.defining point) ≠ 0) {velocity : Point size}
    (angularTangent : inner ℝ point.2 velocity.2 = 0)
    (levelTangent : pairing velocity (unitNormal graph.defining point) = 0) :
    ∃ curve : ℝ → Point size, curve 0 = point ∧ ContDiffAt ℝ 2 curve 0 ∧
      HasDerivAt curve velocity 0 ∧ ∀ᶠ time in 𝓝 0, curve time ∈ graph.carrier := by
  obtain ⟨tube, sphere, equation⟩ := member
  have regular : ContDiffAt ℝ 2 graph.defining point :=
    (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds tube)).of_le (by simp)
  let constraint := fun pos : Point size => (graph.defining pos, ‖pos.2‖ ^ 2)
  let differential := fderiv ℝ graph.defining point
  let normal := grad graph.defining point
  let linear := differential.prod (2 • (innerSL ℝ point.2).comp (ContinuousLinearMap.snd ℝ ℝ (Vector size)))
  have diff := (regular.differentiableAt (by norm_num)).hasFDerivAt
  have derivative : HasFDerivAt constraint linear point :=
    diff.prodMk ((ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.norm_sq)
  have radial : inner ℝ point.2 point.2 = 1 := by simp [sphere]
  have orth : inner ℝ point.2 normal.2 = 0 := (real_inner_comm _ _).trans (grad_radial_inner radial)
  have evalNormal : differential normal = pairing normal normal :=
    (pairing_grad_apply diff.differentiableAt _ orth).symm
  have normalPositive : differential normal ≠ 0 := by
    rw [evalNormal, ← regularLevel_sq_length]
    exact pow_ne_zero 2 nonzero
  have evalVel : differential velocity = 0 := by
    rw [← pairing_grad_apply diff.differentiableAt _ angularTangent]
    rw [regularLevel_pairing_comm, unitNormal, regularLevel_pairing_smul_left] at levelTangent
    exact (mul_eq_zero.mp levelTangent).resolve_left (inv_ne_zero nonzero)
  have linearEval (vec : Point size) : linear vec = (differential vec, 2 * inner ℝ point.2 vec.2) := by
    simp [linear, two_smul, two_mul]
  have onto : linear.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨height, radius⟩
    let radialVec : Point size := (0, point.2)
    let scale := (height - (radius / 2) * differential radialVec) / differential normal
    refine ⟨scale • normal + (radius / 2) • radialVec, ?_⟩
    change linear _ = _
    rw [linearEval]
    apply Prod.ext
    · simp [scale, map_add, map_smul, normalPositive]
    · simp [radialVec, inner_add_right, real_inner_smul_right, orth, sphere]
      ring
  have kernel : linear velocity = 0 := by simp [linearEval, evalVel, angularTangent]
  obtain ⟨curve, base, smooth, slope, levelSet⟩ := Cartan.regularLevelTestCurve
    (constraint := constraint) (regular.prodMk (contDiffAt_snd.norm_sq (𝕜 := ℝ))) derivative onto kernel
  refine ⟨curve, base, smooth, slope, ?_⟩
  have tends : Tendsto curve (𝓝 0) (𝓝 point) := base ▸ smooth.continuousAt
  filter_upwards [levelSet, tends.eventually (graph.tube_open.mem_nhds tube)] with time equal inside
  have normEq := congrArg Prod.snd equal
  change ‖(curve time).2‖ ^ 2 = ‖point.2‖ ^ 2 at normEq
  rw [sphere] at normEq
  exact ⟨inside, by nlinarith [norm_nonneg (curve time).2], (congrArg Prod.fst equal).trans equation⟩

end Cartan.AngularCylinder
