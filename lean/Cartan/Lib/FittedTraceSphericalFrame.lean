import Cartan.Lib.FittedTraceRealCofactors
import Cartan.Lib.BindingWeylFrozenShape
import Cartan.Proof.cartan_equator_normal_extension_slope_sq

noncomputable section

open scoped InnerProductSpace Matrix

namespace Cartan.FittedTraceSphericalFrame

open FittedTraceRealCofactors FittedTraceCofactorFrame FoldedMeridianCofactor

def adjEntry (tan : Fin 2 → Vec 4) (first second : Fin 2) :=
  (-1 : ℝ) ^ (first.val + second.val) * ⟪tan (opposite first), tan (opposite second)⟫_ℝ

def meridianSum (normal : Vec 4) (tan : Fin 2 → Vec 4) (accel : Fin 2 → Fin 2 → Vec 4) :=
  ∑ first, ∑ second, adjEntry tan first second * ⟪normal,accel first second⟫_ℝ

def traceNumerator (dim : ℕ) (point normal : Vec 4) (tan : Fin 2 → Vec 4) (accel : Fin 2 → Fin 2 → Vec 4) :=
  meridianSum normal tan accel / ‖normal‖ ^ 2 - (∑ index, gap normal.ofLp index / gap point.ofLp index) -
    (dim - 1 : ℕ) * normal 2 / point 2

theorem normal_direction {points : Field (Vec 4)} {beta label : ℝ} (hr : 0 < Real.sin beta) :
    compactNormal points beta label = direction (coneNormal points beta label) := by
  let base := points beta label
  let left := derivAxis 0 points beta label
  let right := derivAxis 1 points beta label
  have factor : coneNormal points beta label = (Real.sin beta)⁻¹ • areaNormal base left right := by
    change areaNormal base ((1 : ℝ)⁻¹ • left) ((Real.sin beta)⁻¹ • right) = _
    ext slot
    fin_cases slot <;> simp [area_entries, PiLp.smul_apply] <;> ring
  rw [factor, Proof.EquatorNormalExtensionSlopeSq.direction_smul_pos (inv_pos.mpr hr)]
  rfl

theorem area_det (point : Vec 4) (tan : Fin 2 → Vec 4) (unit : ‖point‖ = 1)
    (perp : ∀ axis, ⟪point,tan axis⟫_ℝ = 0) :
    ‖areaNormal point (tan 0) (tan 1)‖ ^ 2 =
      ⟪tan 0,tan 0⟫_ℝ * ⟪tan 1,tan 1⟫_ℝ - ⟪tan 0,tan 1⟫_ℝ * ⟪tan 1,tan 0⟫_ℝ := by
  rw [area_sq, Matrix.det_fin_three]
  simp only [Matrix.gram_apply, Matrix.cons_val, perp, real_inner_self_eq_norm_sq, unit, one_pow, zero_mul, mul_zero, one_mul, add_zero, sub_zero]

private theorem scaled_trace (normal : Vec 4) (tan : Fin 2 → Vec 4) (accel : Fin 2 → Fin 2 → Vec 4)
    {radius : ℝ} (hr : radius ≠ 0) (hn : ‖normal‖ ≠ 0)
    (area : ‖normal‖ ^ 2 = ⟪tan 0,tan 0⟫_ℝ * ⟪tan 1,tan 1⟫_ℝ - ⟪tan 0,tan 1⟫_ℝ * ⟪tan 1,tan 0⟫_ℝ) :
    let metric : SqMat 2 := Matrix.of fun first second => (axisScale radius first * axisScale radius second) * ⟪tan first,tan second⟫_ℝ
    let form : SqMat 2 := Matrix.of fun first second => (axisScale radius first * axisScale radius second) *
      ⟪normal,accel first second⟫_ℝ / ‖normal‖
    (metric⁻¹ * form).trace = meridianSum normal tan accel / ‖normal‖ ^ 2 / ‖normal‖ := by
  dsimp only
  rw [BindingWeylFrozenShape.trace_inverse_two]
  have det : (Matrix.of (fun first second : Fin 2 => (axisScale radius first * axisScale radius second) * ⟪tan first,tan second⟫_ℝ)).det =
      radius ^ 2 * ‖normal‖ ^ 2 := by
    rw [Matrix.det_fin_two,area]
    norm_num [axisScale]; ring
  rw [det]
  norm_num [meridianSum, adjEntry, opposite, axisScale, Fin.sum_univ_two, real_inner_comm (tan 0) (tan 1)]
  field_simp <;> ring

theorem physical_trace {points : Field (Vec 4)} {beta label : ℝ} (dim : ℕ) (hr : 0 < Real.sin beta)
    (unit : ‖points beta label‖ = 1) (perp : ∀ axis, ⟪points beta label,tangent points beta label axis⟫_ℝ = 0)
    (hn : ‖coneNormal points beta label‖ ≠ 0) :
    (physicalGeometry dim points beta label).trace = traceNumerator dim (points beta label) (coneNormal points beta label)
      (tangent points beta label) (secondJet points beta label) / ‖coneNormal points beta label‖ := by
  let normal := coneNormal points beta label
  let base := points beta label
  let tan := tangent points beta label
  let accel := secondJet points beta label
  let scale := axisScale (Real.sin beta)
  have hs (axis : Fin 2) : scale axis ≠ 0 := by by_cases h : axis = 0 <;> simp [scale,axisScale,h,hr.ne']
  have d1 (axis : Fin 2) : derivAxis axis points beta label = scale axis • tan axis := by
    change _ = scale axis • ((scale axis)⁻¹ • derivAxis axis points beta label)
    rw [smul_smul,mul_inv_cancel₀ (hs axis),one_smul]
  have d2 (first second : Fin 2) : derivAxis first (derivAxis second points) beta label = (scale first * scale second) • accel first second := by
    simp only [accel,secondJet,← show axisScale (Real.sin beta) = scale from rfl,smul_smul]
    rw [show scale first * scale second * ((scale first)⁻¹ * (scale second)⁻¹) = 1 by field_simp [hs],one_smul]
  let metric : SqMat 2 := Matrix.of fun first second => (scale first * scale second) * ⟪tan first,tan second⟫_ℝ
  let form : SqMat 2 := Matrix.of fun first second => (scale first * scale second) * ⟪normal,accel first second⟫_ℝ / ‖normal‖
  have me : (Matrix.of fun first second => ⟪derivAxis first points beta label, derivAxis second points beta label⟫_ℝ) = metric := by
    ext first second
    simp only [metric, Matrix.of_apply,d1,real_inner_smul_left,real_inner_smul_right]; ring
  have fe : (Matrix.of fun first second => ⟪derivAxis first (derivAxis second points) beta label,compactNormal points beta label⟫_ℝ) = form := by
    ext first second
    simp only [form,Matrix.of_apply,d2,normal_direction hr,direction,real_inner_smul_left,real_inner_smul_right,
      ← show coneNormal points beta label = normal from rfl,real_inner_comm (accel _ _) _]
    ring
  have curv := scaled_trace normal tan accel hr.ne' hn (area_det base tan unit perp)
  have orbits : (∑ index, -(gap (compactNormal points beta label).ofLp index / gap base.ofLp index)) =
      -(∑ index, gap normal.ofLp index / gap base.ofLp index) / ‖normal‖ := by
    rw [normal_direction hr]
    simp only [direction, gap_scale, ← Finset.sum_neg_distrib]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro index _; dsimp only [normal]; ring
  have ax : -compactNormal points beta label 2 / base 2 = -normal 2 / base 2 / ‖normal‖ := by
    rw [normal_direction hr]; change -(‖normal‖⁻¹ * normal 2) / base 2 = _; ring
  dsimp only [physicalGeometry]
  rw [me,fe,show (metric⁻¹ * form).trace = _ from curv,orbits,ax]
  unfold traceNumerator
  change meridianSum normal tan accel / ‖normal‖ ^ 2 / ‖normal‖ + _ + _ = (meridianSum normal tan accel / ‖normal‖ ^ 2 - _ - _) / ‖normal‖
  ring

theorem physical_trace_zero {points : Field (Vec 4)} {beta label : ℝ} (dim : ℕ) (hr : 0 < Real.sin beta)
    (zero : coneNormal points beta label = 0) : (physicalGeometry dim points beta label).trace = 0 := by
  have hz : compactNormal points beta label = 0 := by rw [normal_direction hr,zero]; simp [direction]
  have gaps (index : Fin 3) : gap (0 : Fin 4 → ℝ) index = 0 := by fin_cases index <;> simp [gap]
  have matZero : (Matrix.of fun _ _ : Fin 2 => (0 : ℝ)) = 0 := rfl
  simp [physicalGeometry, hz, gaps, matZero]

end Cartan.FittedTraceSphericalFrame
