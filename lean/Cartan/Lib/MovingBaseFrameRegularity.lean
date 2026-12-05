import Cartan.Lib.MovingRayControls

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.MovingBaseFrameRegularity

open MovingRayControls SpatialHolomorphicDerivatives

def chamber : Set (ℝ × ℝ) := Ioo 0 (Real.pi / 2) ×ˢ Ioo 0 (Real.pi / 6)

theorem chamber_open : IsOpen chamber := isOpen_Ioo.prod isOpen_Ioo

theorem radius_mem {point : ℝ × ℝ} (inside : point ∈ chamber) : Real.sin point.1 ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have lo := Real.sin_pos_of_pos_of_lt_pi inside.1.1 (by linarith [inside.1.2, Real.pi_pos])
  have co := Real.cos_pos_of_mem_Ioo (x := point.1) ⟨by linarith [inside.1.1, Real.pi_pos], inside.1.2⟩
  exact ⟨sq_pos_of_pos lo, by nlinarith [Real.sin_sq_add_cos_sq point.1, sq_pos_of_pos co]⟩

private theorem spatial_axis {field : Field ℝ} {point : ℝ × ℝ} (sm : ContDiffAt ℝ ∞ (Function.uncurry field) point) (axis : Fin 2) :
    ContDiffAt ℝ 6 (Function.uncurry (derivAxis axis field)) point := by
  let family : ℂ → Field ℝ := fun _ => field
  have reg : ContDiffAt ℝ (6 + 1 : ℕ) (uncurried family) (0, point) := (sm.of_le (by simp)).comp (0, point) contDiffAt_snd
  exact (contDiffAt_derivAxis (order := 6) reg axis).comp point (contDiffAt_const.prodMk contDiffAt_id)

private theorem smooth_four {source : Type*} [NormedAddCommGroup source] [NormedSpace ℝ source]
    {first second third fourth : source → ℝ} {point : source}
    (hfirst : ContDiffAt ℝ 6 first point) (hsecond : ContDiffAt ℝ 6 second point)
    (hthird : ContDiffAt ℝ 6 third point) (hfourth : ContDiffAt ℝ 6 fourth point) :
    ContDiffAt ℝ 6 (fun arg => (!₂[first arg, second arg, third arg, fourth arg] : Vec 4)) point := by
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index
  · exact hfirst
  · exact hsecond
  · exact hthird
  · exact hfourth

private theorem rotate_reg {source : Type*} [NormedAddCommGroup source] [NormedSpace ℝ source]
    {angle : source → ℝ} {field : source → Vec 4} {point : source}
    (ang : ContDiffAt ℝ 6 angle point) (reg : ContDiffAt ℝ 6 field point) :
    ContDiffAt ℝ 6 (fun arg => rotateSection (angle arg) (field arg)) point := by
  have coord := (contDiffAt_piLp 2).mp reg
  unfold rotateSection
  apply smooth_four <;> fun_prop

theorem frame_smooth {data : MovingData} (chart : closedChart data) {point : ℝ × ℝ} (inside : point ∈ chamber) :
    ContDiffAt ℝ 6 (fun arg : ℝ × ℝ => foldedFrame firstScale secondScale data.base arg.1 arg.2) point := by
  let radius (arg : ℝ × ℝ) := Real.sin arg.1
  let axial (arg : ℝ × ℝ) := Real.cos arg.1
  let radial (arg : ℝ × ℝ) := radius arg ^ 2
  let sine (arg : ℝ × ℝ) := Real.sin (3 * arg.2)
  let cosine (arg : ℝ × ℝ) := Real.cos (3 * arg.2)
  let angular (arg : ℝ × ℝ) := sine arg ^ 2
  let prodSq (arg : ℝ × ℝ) := angular arg * (1 - angular arg)
  let height (arg : ℝ × ℝ) := radialRowAt firstScale data.base.height (radial arg)
  let turn := turnField firstScale secondScale data.base
  let coord (arg : ℝ × ℝ) := (radial arg, angular arg)
  let angle (arg : ℝ × ℝ) := arg.2 + Real.arctan (sine arg * cosine arg * turn (radial arg) (angular arg))
  let factor (arg : ℝ × ℝ) := (1 + prodSq arg * turn (radial arg) (angular arg) ^ 2)⁻¹
  let tangent (arg : ℝ × ℝ) := 1 + factor arg * (3 * (1 - 2 * angular arg) * turn (radial arg) (angular arg) +
    6 * prodSq arg * deriv (turn (radial arg)) (angular arg))
  let slope (arg : ℝ × ℝ) := -(3 * height arg + 2 * radial arg * deriv (radialRowAt firstScale data.base.height) (radial arg)) * tangent arg +
    6 * radial arg * (1 - angular arg) * deriv (fun val => turn val (angular arg)) (radial arg) * height arg * factor arg
  let meridian (arg : ℝ × ℝ) := -radial arg * height arg * tangent arg + (1 - radial arg) * slope arg
  let axialNormal (arg : ℝ × ℝ) := -height arg * tangent arg - slope arg
  let ray (arg : ℝ × ℝ) : Vec 4 := !₂[radius arg, 0, axial arg, radius arg ^ 3 * sine arg * height arg]
  let normal (arg : ℝ × ℝ) : Vec 4 := !₂[radial arg * sine arg * meridian arg, -3 * radial arg * cosine arg * height arg,
    axial arg * radius arg ^ 3 * sine arg * axialNormal arg, tangent arg]
  have hr : radial point ∈ Ioo 0 1 := radius_mem inside
  have rr : ContDiffAt ℝ 6 radius point := by dsimp [radius]; fun_prop
  have cr : ContDiffAt ℝ 6 axial point := by dsimp [axial]; fun_prop
  have sr : ContDiffAt ℝ 6 radial point := rr.pow 2
  have ss : ContDiffAt ℝ 6 sine point := by dsimp [sine]; fun_prop
  have cc : ContDiffAt ℝ 6 cosine point := by dsimp [cosine]; fun_prop
  have vr : ContDiffAt ℝ 6 angular point := ss.pow 2
  have er : ContDiffAt ℝ 6 prodSq point := vr.mul (contDiffAt_const.sub vr)
  have regc : ContDiffAt ℝ 6 coord point := sr.prodMk vr
  have ht := row_smooth scales_pos.1 hr data.base.height
  have hrh : ContDiffAt ℝ 6 height point := (ht.of_le (by simp)).comp point sr
  have hdh := (ht.derivWithin (m := 6) (by simp)).comp point sr
  have htreg : ContDiffAt ℝ ∞ (Function.uncurry turn) (coord point) := turn_smooth data.base hr
  have tr : ContDiffAt ℝ 6 (fun arg => turn (radial arg) (angular arg)) point := (htreg.of_le (by simp)).comp point regc
  have ts : ContDiffAt ℝ 6 (fun arg => deriv (fun val => turn val (angular arg)) (radial arg)) point := (spatial_axis htreg 0).comp point regc
  have tv : ContDiffAt ℝ 6 (fun arg => deriv (turn (radial arg)) (angular arg)) point := (spatial_axis htreg 1).comp point regc
  have vrng : 0 ≤ angular point ∧ angular point ≤ 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have ev : 0 ≤ prodSq point := mul_nonneg vrng.1 (sub_nonneg.mpr vrng.2)
  have den : 1 + prodSq point * turn (radial point) (angular point) ^ 2 ≠ 0 := by positivity
  have fr : ContDiffAt ℝ 6 factor point := (contDiffAt_const.add (er.mul (tr.pow 2))).inv den
  have tanReg : ContDiffAt ℝ 6 tangent point := contDiffAt_const.add (fr.mul
    (((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul vr))).mul tr).add ((contDiffAt_const.mul er).mul tv)))
  have slopeReg : ContDiffAt ℝ 6 slope point := by dsimp only [slope]; fun_prop
  have merReg : ContDiffAt ℝ 6 meridian point := by dsimp only [meridian]; fun_prop
  have axReg : ContDiffAt ℝ 6 axialNormal point := by dsimp only [axialNormal]; fun_prop
  have rayReg : ContDiffAt ℝ 6 ray point := by dsimp only [ray]; apply smooth_four <;> fun_prop
  have normalReg : ContDiffAt ℝ 6 normal point := by dsimp only [normal]; apply smooth_four <;> fun_prop
  have angleReg : ContDiffAt ℝ 6 angle point := contDiffAt_snd.add (Real.contDiff_arctan.contDiffAt.comp point ((ss.mul cc).mul tr))
  have rpos : 0 < radius point := Real.sin_pos_of_pos_of_lt_pi inside.1.1 (by linarith [inside.1.2, Real.pi_pos])
  have cpos : 0 < cosine point := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.2.1, Real.pi_pos], by linarith [inside.2.2]⟩
  have ray_ne : ray point ≠ 0 := fun eq => rpos.ne' (congrArg (fun vec : Vec 4 => vec 0) eq)
  have normal_ne : normal point ≠ 0 := by
    intro eq
    have tan0 : tangent point = 0 := congrArg (fun vec : Vec 4 => vec 3) eq
    have coord0 : -3 * radial point * cosine point * height point = 0 := congrArg (fun vec : Vec 4 => vec 1) eq
    have hzero : height point = 0 := (mul_eq_zero.mp coord0).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hr.1.ne') cpos.ne')
    have s0 : slope point = 0 := by simp [slope, tan0, hzero]
    have check := (chart 0 (Or.inl ⟨by norm_num, by norm_num⟩) point.2 ⟨inside.2.1.le, inside.2.2.le⟩
      (radial point) ⟨hr.1.le, hr.2.le⟩).1
    change 0 < (1 + radial point ^ 3 * angular point * height point ^ 2) * tangent point ^ 2 +
      radial point ^ 2 * ((1 - radial point) * angular point * slope point ^ 2 + 9 * (1 - angular point) * height point ^ 2) at check
    simp [tan0, s0, hzero] at check
  exact (rotate_reg angleReg (((rayReg.norm ℝ ray_ne).inv (norm_ne_zero_iff.mpr ray_ne)).smul rayReg)).prodMk
    (rotate_reg angleReg (((normalReg.norm ℝ normal_ne).inv (norm_ne_zero_iff.mpr normal_ne)).smul normalReg))

theorem rawRay_smooth {data : MovingData} (chart : closedChart data) {point : State} (inside : point.2 ∈ chamber) :
    ContDiffAt ℝ 6 (uncurried (rawRay data.base data.seed data.profile)) point := by
  have frameReg := (frame_smooth chart inside).comp point contDiffAt_snd
  have first (slot : Fin 4) := ((contDiffAt_piLp 2).mp frameReg.fst) slot
  have second (slot : Fin 4) := ((contDiffAt_piLp 2).mp frameReg.snd) slot
  have angles := (angle_smooth data.seed data.profile (point := (point.1, Real.sin point.2.1 ^ 2, Real.sin (3 * point.2.2))) (radius_mem inside)).of_le (m := 6) (by norm_num)
  have angleReg : ContDiffAt ℝ 6 (fun arg : State => normalAngle data.seed data.profile arg.1 (Real.sin arg.2.1 ^ 2) (Real.sin (3 * arg.2.2))) point :=
    angles.comp (f := fun arg : State => (arg.1, Real.sin arg.2.1 ^ 2, Real.sin (3 * arg.2.2))) point (by fun_prop)
  have lift : ContDiff ℝ 6 Complex.ofReal := Complex.ofRealCLM.contDiff
  apply contDiffAt_pi.mpr
  intro slot
  exact ((lift.contDiffAt.comp point (first slot)).mul ((Complex.contDiff_cos.restrict_scalars ℝ).contDiffAt.comp point angleReg)).add
    ((lift.contDiffAt.comp point (second slot)).mul ((Complex.contDiff_sin.restrict_scalars ℝ).contDiffAt.comp point angleReg))

end Cartan.MovingBaseFrameRegularity
