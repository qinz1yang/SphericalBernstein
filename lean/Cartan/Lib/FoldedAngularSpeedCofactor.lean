import Cartan.Lib.FoldedMeridianCofactor
import Cartan.Lib.FoldedLogGraphContactGram

noncomputable section

open Function Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedAngularSpeedCofactor

open FoldedMeridianCofactor FoldedLogMeridianModel FoldedLogMeridianWeights FoldedLogGraphContactGram

def blade (field : Field (Vec 4)) (time label : ℝ) :=
  areaNormal (field time label) (derivAxis 0 field time label) (derivAxis 1 field time label)

theorem triangular (point left right : Vec 4) (scale shear : ℝ) :
    areaNormal point (scale • left) (shear • left + right) = scale • areaNormal point left right := by
  simp only [area_entries]
  ext slot
  fin_cases slot <;> simp [PiLp.smul_apply, PiLp.add_apply] <;> ring

theorem lift_differential {param : ℝ} (hp : 0 < param) {angular : Field (Vec 3)} {time label : ℝ}
    (diff : DifferentiableAt ℝ (uncurry angular) (time,label)) :
    let rad := radius param time
    let pole := axis param time
    derivAxis 0 (lift param angular) time label = FoldedLogMeridianModel.insert
      (rad • derivAxis 0 angular time label + (-rad * pole ^ 2) • angular time label, pole * rad ^ 2) ∧
    derivAxis 1 (lift param angular) time label = FoldedLogMeridianModel.insert (rad • derivAxis 1 angular time label, 0) := by
  have along := diff.comp (f := fun value : ℝ => (value,label)) time
    (differentiableAt_id.prodMk (differentiableAt_const _))
  have across := diff.comp (f := fun value : ℝ => (time,value)) label
    ((differentiableAt_const _).prodMk differentiableAt_id)
  exact ⟨(FoldedLogMeridianModel.insert.hasFDerivAt.comp_hasDerivAt _
    (((radius_derivative hp time).smul along.hasDerivAt).prodMk (axis_derivative hp time))).deriv,
    (FoldedLogMeridianModel.insert.hasFDerivAt.comp_hasDerivAt _
      ((across.hasDerivAt.const_smul (radius param time)).prodMk (hasDerivAt_const label (axis param time)))).deriv⟩

private theorem packed_pairing (point left right speed : Vec 3) (rad pole : ℝ) :
    let put := FoldedLogMeridianModel.insert
    ⟪put (rad • speed,0), areaNormal (put (rad • point,pole))
      (put (rad • left + (-rad * pole ^ 2) • point,pole * rad ^ 2)) (put (rad • right,0))⟫_ℝ =
      pole * rad ^ 3 * (⟪left,crossVec right speed⟫_ℝ - (rad^2 + pole^2) * ⟪point,crossVec right speed⟫_ℝ) := by
  simp [area_entries, FoldedLogMeridianModel.insert, crossVec, cross_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, PiLp.smul_apply]
  ring

theorem lift_pairing {param : ℝ} (hp : 0 < param) {angular : Field (Vec 3)} {time label : ℝ}
    (diff : DifferentiableAt ℝ (uncurry angular) (time,label))
    (unit : ∀ᶠ site in 𝓝 (time,label), ‖uncurry angular site‖ = 1) (speed : Vec 3) (width : ℝ)
    (cross_eq : crossVec (derivAxis 1 angular time label) speed = width • angular time label) :
    ⟪FoldedLogMeridianModel.insert (radius param time • speed, 0), blade (lift param angular) time label⟫_ℝ =
      -(axis param time * radius param time ^ 3 * width) := by
  obtain ⟨left,right⟩ := lift_differential hp diff
  have orth := (real_inner_comm ..).trans (FoldedContactFrameCalculus.unit_partial diff unit 0)
  have normPoint : ‖angular time label‖ = 1 := unit.self_of_nhds
  rw [blade, left, right]
  change ⟪_, areaNormal (FoldedLogMeridianModel.insert (_, _)) _ _⟫_ℝ = _
  rw [packed_pairing, unit_weights hp time, cross_eq, real_inner_smul_right, real_inner_smul_right,
    orth, real_inner_self_eq_norm_sq, normPoint]
  ring

theorem lift_norm {param : ℝ} (hp : 0 < param) {angular : Field (Vec 3)} {time label : ℝ}
    (diff : DifferentiableAt ℝ (uncurry angular) (time,label))
    (unit : ∀ᶠ site in 𝓝 (time,label), ‖uncurry angular site‖ = 1) :
    ‖blade (lift param angular) time label‖ = (radius param time ^ 2 * axis param time) *
      Real.sqrt (gram param time (derivAxis 0 angular time label) (derivAxis 1 angular time label)) := by
  let rad := radius param time
  let pole := axis param time
  let point := angular time label
  let field := lift param angular
  have unitP : ⟪point,point⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖point‖ = 1 from unit.self_of_nhds, one_pow]
  have ox := FoldedContactFrameCalculus.unit_partial diff unit 0
  have oz := FoldedContactFrameCalculus.unit_partial diff unit 1
  obtain ⟨left,right⟩ := lift_differential hp diff
  have bb : ⟪field time label,field time label⟫_ℝ = 1 := by
    change ⟪FoldedLogMeridianModel.insert (rad • point,pole),FoldedLogMeridianModel.insert (rad • point,pole)⟫_ℝ = _
    rw [inner_insert, real_inner_smul_left, real_inner_smul_right, unitP]
    linear_combination unit_weights hp time
  have bx : ⟪field time label, derivAxis 0 field time label⟫_ℝ = 0 := by
    rw [show derivAxis 0 field time label = _ from left]
    change ⟪FoldedLogMeridianModel.insert (rad • point,pole),FoldedLogMeridianModel.insert (_,_)⟫_ℝ = _
    rw [inner_insert, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, unitP, ox]; ring
  have bz : ⟪field time label, derivAxis 1 field time label⟫_ℝ = 0 := by
    rw [show derivAxis 1 field time label = _ from right]
    change ⟪FoldedLogMeridianModel.insert (rad • point,pole),FoldedLogMeridianModel.insert (_,_)⟫_ℝ = _
    rw [inner_insert, real_inner_smul_left, real_inner_smul_right, oz]; ring
  have sqEq : ‖blade field time label‖ ^ 2 =
      (Matrix.of fun first second : Fin 2 => ⟪derivAxis first field time label,derivAxis second field time label⟫_ℝ).det := by
    rw [blade,area_sq,Matrix.det_fin_three,Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val, Matrix.of_apply, bb, bx, bz,
      (real_inner_comm _ _).trans bx, (real_inner_comm _ _).trans bz]
    ring
  rw [gram_det hp diff unit] at sqEq
  rw [← Real.sqrt_sq (norm_nonneg (blade field time label)),sqEq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (sq_nonneg _) (axis_pos hp time).le)]

end Cartan.FoldedAngularSpeedCofactor
