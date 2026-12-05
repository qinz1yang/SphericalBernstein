import Cartan.Spec.cylinder_band_coordinate_geometry
import Cartan.Lib.PolarSectionBlocks

noncomputable section

open Cartan.Round Cartan.Cylinder Set
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Proof

private def bandJoin {left right : ℕ} :
    WithLp 2 (Space left × Space right) ≃ₗᵢ[ℝ] Space (left + right) :=
  (Cartan.split left right).symm

private theorem bandJoin_apply {left right : ℕ} (front : Space left) (back : Space right) :
    bandJoin (WithLp.toLp 2 (front, back)) = join front back := by
  apply (Cartan.split left right).injective
  rw [Cartan.Polar.split_join_blocks]
  exact (Cartan.split left right).apply_symm_apply _

private theorem split_nonaxial (dim : ℕ) (point : Space (dim + 6)) :
    (Cartan.split dim 6 point).snd = nonaxial dim point := by
  ext index
  rfl

private theorem split_horizontal (point : Space 7) :
    (Cartan.split 6 1 point).fst = horizontal point := by
  ext index
  rfl

private theorem split_axial (point : Space 7) :
    Cartan.lastCoord (Cartan.split 6 1 point).snd = axial point := by
  rfl

private theorem block_norm_sq {left right : ℕ} (point : Space (left + right)) :
    ‖point‖ ^ 2 = ‖(Cartan.split left right point).fst‖ ^ 2 +
      ‖(Cartan.split left right point).snd‖ ^ 2 := by
  conv_lhs => rw [← (Cartan.split left right).norm_map point]
  simp only [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  rfl

private theorem quotient_inner (first second : Space 7) :
    ⟪first, second⟫_ℝ = axial first * axial second + ⟪horizontal first, horizontal second⟫_ℝ := by
  rw [← (Cartan.split 6 1).inner_map_map first second, WithLp.prod_inner_apply]
  change ⟪(Cartan.split 6 1 first).fst, (Cartan.split 6 1 second).fst⟫_ℝ +
    ⟪(Cartan.split 6 1 first).snd, (Cartan.split 6 1 second).snd⟫_ℝ = _
  rw [split_horizontal, split_horizontal, ← Cartan.lastCoord.inner_map_map, split_axial, split_axial]
  simp [add_comm, mul_comm]

private theorem band_hyperbolic (time : ℝ) : (Real.cosh time)⁻¹ ^ 2 + Real.tanh time ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos time).ne']
  linarith [Real.cosh_sq_sub_sinh_sq time]

private theorem band_tanh_pos {time : ℝ} (positive : 0 < time) : 0 < Real.tanh time := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr positive) (Real.cosh_pos _)

private theorem band_unique (dim : ℕ) (point : Cartan.Sphere (dim + 5))
    (inBand : ‖nonaxial dim point.val‖ ∈ Ioo 0 1) :
    ∃! coord : ℝ × Space 6 × Space dim, 0 < coord.1 ∧ ‖coord.2.1‖ = 1 ∧
      ‖coord.2.2‖ = 1 ∧ location coord.1 coord.2.1 coord.2.2 = point.val := by
  let front := (Cartan.split dim 6 point.val).fst
  let back := (Cartan.split dim 6 point.val).snd
  have backBand : ‖back‖ ∈ Ioo (0 : ℝ) 1 := by simpa only [back, split_nonaxial] using inBand
  have unit : ‖point.val‖ = 1 := by simp
  have square : ‖front‖ ^ 2 + ‖back‖ ^ 2 = 1 := by
    have identity := block_norm_sq (left := dim) (right := 6) point.val
    rw [unit] at identity
    simpa [front, back] using identity.symm
  have frontBand : ‖front‖ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨backPos, backSmall⟩ := backBand
    constructor <;> nlinarith [norm_nonneg front, sq_nonneg (1 - ‖back‖), sq_nonneg (1 - ‖front‖)]
  let time := Real.artanh ‖front‖
  have timePos : 0 < time := Real.artanh_pos frontBand
  have tanhEq : Real.tanh time = ‖front‖ :=
    Real.tanh_artanh ⟨by linarith [frontBand.1], frontBand.2⟩
  have sechEq : (Real.cosh time)⁻¹ = ‖back‖ := by
    have identity := band_hyperbolic time
    rw [tanhEq] at identity
    have sqEq : (Real.cosh time)⁻¹ ^ 2 = ‖back‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp sqEq
  have normed {size : ℕ} (block : Space size) (positive : 0 < ‖block‖) :
      ‖‖block‖⁻¹ • block‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), inv_mul_cancel₀ positive.ne']
  refine ⟨(time, ‖back‖⁻¹ • back, ‖front‖⁻¹ • front),
    ⟨timePos, normed _ backBand.1, normed _ frontBand.1, ?_⟩, ?_⟩
  · apply (Cartan.split dim 6).injective
    rw [location, Cartan.Polar.split_join_blocks, tanhEq, sechEq, smul_smul, smul_smul,
      mul_inv_cancel₀ frontBand.1.ne', mul_inv_cancel₀ backBand.1.ne', one_smul, one_smul]
    rfl
  · rintro ⟨otherTime, angle, direction⟩ ⟨otherPos, angleUnit, dirUnit, locationEq⟩
    change location otherTime angle direction = point.val at locationEq
    have compare := congrArg (Cartan.split dim 6) locationEq
    rw [location, Cartan.Polar.split_join_blocks] at compare
    have frontEq : Real.tanh otherTime • direction = front := congrArg WithLp.fst compare
    have backEq : (Real.cosh otherTime)⁻¹ • angle = back := congrArg WithLp.snd compare
    have frontNorm := congrArg norm frontEq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (band_tanh_pos otherPos), dirUnit, mul_one] at frontNorm
    have equalTime : otherTime = time := Real.tanh_injective (frontNorm.trans tanhEq.symm)
    subst otherTime
    rw [tanhEq] at frontEq
    rw [sechEq] at backEq
    have recover {size : ℕ} {scalar : ℝ} (nonzero : scalar ≠ 0) (vector : Space size) :
        scalar⁻¹ • (scalar • vector) = vector := by rw [smul_smul, inv_mul_cancel₀ nonzero, one_smul]
    have blocks : (angle, direction) = (‖back‖⁻¹ • back, ‖front‖⁻¹ • front) := Prod.ext
      ((recover backBand.1.ne' angle).symm.trans (congrArg (‖back‖⁻¹ • ·) backEq))
      ((recover frontBand.1.ne' direction).symm.trans (congrArg (‖front‖⁻¹ • ·) frontEq))
    exact congrArg (time, ·) blocks

private theorem band_deriv_tanh (time : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh time)⁻¹ ^ 2) time := by
  have tanhFunction : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  simpa only [tanhFunction, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]
    using (Real.hasDerivAt_sinh time).div (Real.hasDerivAt_cosh time) (Real.cosh_pos time).ne'

private theorem band_deriv_sech (time : ℝ) :
    HasDerivAt (fun time => (Real.cosh time)⁻¹) (-(Real.cosh time)⁻¹ * Real.tanh time) time := by
  convert (Real.hasDerivAt_cosh time).inv (Real.cosh_pos time).ne' using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos time).ne']

private def bandJoinMap (left right : ℕ) : (Space left × Space right) →L[ℝ] Space (left + right) :=
  bandJoin.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space left) (Space right)).symm.toContinuousLinearMap

private theorem bandJoinMap_apply {left right : ℕ} (blocks : Space left × Space right) :
    bandJoinMap left right blocks = join blocks.1 blocks.2 :=
  bandJoin_apply blocks.1 blocks.2

private def bandVelocity {dim : ℕ} (time : ℝ) (angle : Space 6) (direction : Space dim)
    (rate : ℝ) (angular : Space 6) (fiber : Space dim) : Space (dim + 6) :=
  join (((Real.cosh time)⁻¹ ^ 2 * rate) • direction + Real.tanh time • fiber)
    ((-(Real.cosh time)⁻¹ * Real.tanh time * rate) • angle + (Real.cosh time)⁻¹ • angular)

private theorem band_velocity {dim : ℕ} {time : ℝ → ℝ} {angle : ℝ → Space 6}
    {direction : ℝ → Space dim} {rate : ℝ} {angular : Space 6} {fiber : Space dim}
    (timeDeriv : HasDerivAt time rate 0) (angleDeriv : HasDerivAt angle angular 0)
    (directionDeriv : HasDerivAt direction fiber 0) :
    HasDerivAt (fun step => location (time step) (angle step) (direction step))
      (bandVelocity (time 0) (angle 0) (direction 0) rate angular fiber) 0 := by
  have front := ((band_deriv_tanh (time 0)).comp 0 timeDeriv).smul directionDeriv
  have back := ((band_deriv_sech (time 0)).comp 0 timeDeriv).smul angleDeriv
  have pair := front.prodMk back
  have joined := (bandJoinMap dim 6).hasFDerivAt.comp_hasDerivAt 0 pair
  simpa only [bandJoinMap_apply, location, bandVelocity, Function.comp_def, Pi.smul_apply', add_comm]
    using joined

private theorem join_inner {left right : ℕ} (front front' : Space left) (back back' : Space right) :
    ⟪join front back, join front' back'⟫_ℝ = ⟪front, front'⟫_ℝ + ⟪back, back'⟫_ℝ := by
  rw [← bandJoin_apply, ← bandJoin_apply, bandJoin.inner_map_map, WithLp.prod_inner_apply]

private theorem band_velocity_inner {dim : ℕ} (time : ℝ) {angle : Space 6} {direction : Space dim}
    (angleUnit : ‖angle‖ = 1) (dirUnit : ‖direction‖ = 1)
    (rate rate' : ℝ) {angular angular' : Space 6} {fiber fiber' : Space dim}
    (angularPerp : ⟪angular, angle⟫_ℝ = 0) (angularPerp' : ⟪angular', angle⟫_ℝ = 0)
    (fiberPerp : ⟪fiber, direction⟫_ℝ = 0) (fiberPerp' : ⟪fiber', direction⟫_ℝ = 0) :
    ⟪bandVelocity time angle direction rate angular fiber,
      bandVelocity time angle direction rate' angular' fiber'⟫_ℝ =
      (Real.cosh time)⁻¹ ^ 2 * (rate * rate' + ⟪angular, angular'⟫_ℝ) +
      Real.tanh time ^ 2 * ⟪fiber, fiber'⟫_ℝ := by
  have angleSelf : ⟪angle, angle⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, angleUnit, one_pow]
  have dirSelf : ⟪direction, direction⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, dirUnit, one_pow]
  have angleOther : ⟪angle, angular'⟫_ℝ = 0 := by rwa [real_inner_comm]
  have dirOther : ⟪direction, fiber'⟫_ℝ = 0 := by rwa [real_inner_comm]
  simp only [bandVelocity, join_inner, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, angleSelf, dirSelf, angleOther, dirOther, angularPerp, fiberPerp,
    mul_zero, add_zero, zero_add, mul_one]
  linear_combination (Real.cosh time)⁻¹ ^ 2 * rate * rate' * band_hyperbolic time

private theorem band_affine_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (base velocity : E) : HasDerivAt (fun step : ℝ => base + step • velocity) velocity 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const velocity).const_add base

private theorem band_differential {dim : ℕ} (time : ℝ) (angle : Space 6) (direction : Space dim)
    (angleUnit : ‖angle‖ = 1) (dirUnit : ‖direction‖ = 1) (rate : ℝ) (angular : Space 6)
    (fiber : Space dim) (angularPerp : ⟪angular, angle⟫_ℝ = 0) (fiberPerp : ⟪fiber, direction⟫_ℝ = 0) :
    ‖deriv (fun step : ℝ => location (time + step * rate) (angle + step • angular)
      (direction + step • fiber)) 0‖ ^ 2 =
      (rate ^ 2 + ‖angular‖ ^ 2 + Real.sinh time ^ 2 * ‖fiber‖ ^ 2) / Real.cosh time ^ 2 := by
  have derivEq := (band_velocity (band_affine_deriv time rate) (band_affine_deriv angle angular)
    (band_affine_deriv direction fiber)).deriv
  simp only [smul_eq_mul, zero_mul, zero_smul, add_zero] at derivEq
  rw [derivEq, ← real_inner_self_eq_norm_sq,
    band_velocity_inner time angleUnit dirUnit rate rate angularPerp angularPerp fiberPerp fiberPerp,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.tanh_eq_sinh_div_cosh]
  ring

private def quotientSplit : Space 7 →L[ℝ] Space 6 × Space 1 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Space 6) (Space 1)).toContinuousLinearMap.comp
    (Cartan.split 6 1).toContinuousLinearEquiv.toContinuousLinearMap

private def angularMap : Space 7 →L[ℝ] Space 6 := (ContinuousLinearMap.fst ℝ _ _).comp quotientSplit

private def timeMap : Space 7 →L[ℝ] ℝ := Cartan.lastCoord.toContinuousLinearEquiv.toContinuousLinearMap.comp
  ((ContinuousLinearMap.snd ℝ _ _).comp quotientSplit)

private theorem angularMap_apply (point : Space 7) : angularMap point = horizontal point :=
  split_horizontal point

private theorem timeMap_apply (point : Space 7) : timeMap point = axial point := split_axial point

private theorem weight_factor (dim : ℕ) (time : ℝ) (dimBound : 2 ≤ dim) :
    Real.tanh time ^ (dim - 1) * (Real.cosh time)⁻¹ ^ 5 = weight dim time := by
  rw [weight, Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow, ← div_eq_mul_inv,
    div_div, ← pow_add]
  congr 2
  omega

private theorem band_density {dim : ℕ} (dimBound : 2 ≤ dim)
    (chart : Space 5 → Space 7) (base : Space 5) (direction : Space dim)
    (smooth : ContDiffAt ℝ ∞ chart base) (dirUnit : ‖direction‖ = 1)
    (angleUnit : ‖horizontal (chart base)‖ = 1)
    (tangent : ∀ index, ⟪horizontal (first chart base index), horizontal (chart base)⟫_ℝ = 0) :
    Real.tanh (axial (chart base)) ^ (dim - 1) * Real.sqrt (metric
      (fun coord => location (axial (chart coord)) (horizontal (chart coord)) direction) base).det =
      weight dim (axial (chart base)) * Real.sqrt (metric chart base).det := by
  let lifted := fun coord => location (axial (chart coord)) (horizontal (chart coord)) direction
  let time := axial (chart base)
  let angle := horizontal (chart base)
  let scale := (Real.cosh time)⁻¹
  have chartDiff := smooth.differentiableAt (by simp)
  have htime : DifferentiableAt ℝ (fun coord => axial (chart coord)) base := by
    simp only [← timeMap_apply]
    exact timeMap.differentiableAt.comp base chartDiff
  have hangle : DifferentiableAt ℝ (fun coord => horizontal (chart coord)) base := by
    simp only [← angularMap_apply]
    exact angularMap.differentiableAt.comp base chartDiff
  have liftedDiff : DifferentiableAt ℝ lifted base := by
    have hfront := ((band_deriv_tanh time).differentiableAt.comp base htime).smul
      (differentiableAt_const (c := direction) (x := base))
    have hback := ((band_deriv_sech time).differentiableAt.comp base htime).smul hangle
    simpa only [lifted, location, bandJoinMap_apply, Function.comp_def, Pi.smul_apply'] using
      (bandJoinMap dim 6).differentiableAt.comp base (hfront.prodMk hback)
  have column (index : Fin 5) : first lifted base index =
      bandVelocity time angle direction (axial (first chart base index))
        (horizontal (first chart base index)) 0 := by
    let line := fun step : ℝ => base + step • axis index
    have lineDeriv : HasDerivAt line (axis index) 0 := band_affine_deriv base (axis index)
    have lineBase : line 0 = base := by simp [line]
    have along : HasDerivAt (fun step => chart (line step)) (first chart base index) 0 :=
      (show HasFDerivAt chart (fderiv ℝ chart base) (line 0) by
        rw [lineBase]
        exact chartDiff.hasFDerivAt).comp_hasDerivAt 0 lineDeriv
    have liftedAlong : HasDerivAt (fun step => lifted (line step)) (first lifted base index) 0 :=
      (show HasFDerivAt lifted (fderiv ℝ lifted base) (line 0) by
        rw [lineBase]
        exact liftedDiff.hasFDerivAt).comp_hasDerivAt 0 lineDeriv
    have timeAlong := timeMap.hasFDerivAt.comp_hasDerivAt 0 along
    have angleAlong := angularMap.hasFDerivAt.comp_hasDerivAt 0 along
    have physical := band_velocity timeAlong angleAlong (hasDerivAt_const 0 direction)
    have physical' : HasDerivAt (fun step => lifted (line step))
        (bandVelocity time angle direction (axial (first chart base index))
          (horizontal (first chart base index)) 0) 0 := by
      simpa only [Function.comp_def, timeMap_apply, angularMap_apply, lineBase, time, angle,
        lifted] using physical
    exact liftedAlong.deriv.symm.trans physical'.deriv
  have metricEq : metric lifted base = scale ^ 2 • metric chart base := by
    ext row col
    change ⟪first lifted base row, first lifted base col⟫_ℝ =
      scale ^ 2 * ⟪first chart base row, first chart base col⟫_ℝ
    rw [column row, column col, band_velocity_inner time angleUnit dirUnit _ _
      (tangent row) (tangent col) (by simp) (by simp), quotient_inner]
    simp [scale]
  change Real.tanh time ^ (dim - 1) * √(metric lifted base).det =
    weight dim time * √(metric chart base).det
  rw [metricEq, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [show scale ^ 10 = (scale ^ 5) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by exact pow_nonneg (inv_nonneg.mpr (Real.cosh_pos time).le) 5), ← mul_assoc,
    weight_factor dim time dimBound]

theorem cylinder_band_coordinate_geometry : Cartan.Spec.cylinder_band_coordinate_geometry := by
  intro dim dimBound
  refine ⟨band_unique dim, ?_, ?_⟩
  · intro time angle direction _ angleUnit dirUnit
    exact fun rate angular fiber => band_differential time angle direction angleUnit dirUnit rate angular fiber
  · intro chart base direction smooth _ dirUnit angleUnit tangent
    exact band_density dimBound chart base direction smooth dirUnit angleUnit tangent

end Cartan.Proof
