import Cartan.Lib.MovingSplineSpans

noncomputable section

open Set
open scoped ContDiff Real

namespace Cartan.MovingFoldedFrameSmooth

open MovingSplineSpans

variable {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]

theorem partial_smooth {value : Type*} [NormedAddCommGroup value] [NormedSpace ℝ value]
    {family : space → ℝ → value} {arg : space → ℝ} {point : space}
    (smooth : ContDiffAt ℝ ∞ (Function.uncurry family) (point, arg point))
    (input : ContDiffAt ℝ ∞ arg point) :
    ContDiffAt ℝ ∞ (fun pos => deriv (family pos) (arg pos)) point :=
  (smooth.fderiv input (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem vec4 {first second third fourth : space → ℝ} {point : space}
    (hf : ContDiffAt ℝ ∞ first point) (hs : ContDiffAt ℝ ∞ second point)
    (ht : ContDiffAt ℝ ∞ third point) (hh : ContDiffAt ℝ ∞ fourth point) :
    ContDiffAt ℝ ∞ (fun pos => (!₂[first pos, second pos, third pos, fourth pos] : Vec 4)) point := by
  apply (contDiffAt_piLp 2).2
  intro slot
  fin_cases slot <;> assumption

theorem rotate_smooth {angle : space → ℝ} {sectionVec : space → Vec 4} {point : space}
    (ha : ContDiffAt ℝ ∞ angle point) (hv : ContDiffAt ℝ ∞ sectionVec point) :
    ContDiffAt ℝ ∞ (fun pos => rotateSection (angle pos) (sectionVec pos)) point := by
  have component := (contDiffAt_piLp 2).1 hv
  unfold rotateSection
  apply vec4 <;> fun_prop

theorem frame_smooth (base : FoldedBase) (pos : ℝ × ℝ)
    (radial_mem : Real.sin pos.1 ^ 2 ∈ Ioo (0 : ℝ) 1)
    (angular_mem : Real.sin (3 * pos.2) ^ 2 ∈ Ioo (0 : ℝ) 1)
    (cos_ne : Real.cos (3 * pos.2) ≠ 0)
    (base_pos : 0 < (baseFactors firstScale secondScale base (Real.sin pos.1 ^ 2)
      (Real.sin (3 * pos.2) ^ 2)).2.1) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ => foldedFrame firstScale secondScale base pair.1 pair.2) pos := by
  let radius (point : ℝ × ℝ) := Real.sin point.1
  let axial (point : ℝ × ℝ) := Real.cos point.1
  let radial (point : ℝ × ℝ) := radius point ^ 2
  let sine (point : ℝ × ℝ) := Real.sin (3 * point.2)
  let cosn (point : ℝ × ℝ) := Real.cos (3 * point.2)
  let ang (point : ℝ × ℝ) := sine point ^ 2
  let prodSq (point : ℝ × ℝ) := ang point * (1 - ang point)
  let height (point : ℝ × ℝ) := radialRowAt firstScale base.height (radial point)
  let turn (point : ℝ × ℝ) := turnField firstScale secondScale base (radial point) (ang point)
  let angle (point : ℝ × ℝ) := point.2 + Real.arctan (sine point * cosn point * turn point)
  let factor (point : ℝ × ℝ) := (1 + prodSq point * turn point ^ 2)⁻¹
  let tangent (point : ℝ × ℝ) := 1 + factor point * (3 * (1 - 2 * ang point) * turn point +
    6 * prodSq point * deriv (turnField firstScale secondScale base (radial point)) (ang point))
  let slope (point : ℝ × ℝ) := -(3 * height point + 2 * radial point *
    deriv (radialRowAt firstScale base.height) (radial point)) * tangent point +
    6 * radial point * (1 - ang point) *
    deriv (fun arg => turnField firstScale secondScale base arg (ang point)) (radial point) * height point * factor point
  let ray (point : ℝ × ℝ) : Vec 4 := !₂[radius point, 0, axial point, radius point ^ 3 * sine point * height point]
  let normal (point : ℝ × ℝ) : Vec 4 := !₂[radial point * sine point *
    (-radial point * height point * tangent point + (1 - radial point) * slope point),
    -3 * radial point * cosn point * height point,
    axial point * radius point ^ 3 * sine point * (-height point * tangent point - slope point), tangent point]
  have hr : ContDiffAt ℝ ∞ radius pos := by dsimp [radius]; fun_prop
  have ha : ContDiffAt ℝ ∞ axial pos := by dsimp [axial]; fun_prop
  have hrad : ContDiffAt ℝ ∞ radial pos := hr.pow 2
  have hsin : ContDiffAt ℝ ∞ sine pos := by dsimp [sine]; fun_prop
  have hcos : ContDiffAt ℝ ∞ cosn pos := by dsimp [cosn]; fun_prop
  have hang : ContDiffAt ℝ ∞ ang pos := hsin.pow 2
  have hprod : ContDiffAt ℝ ∞ prodSq pos := hang.mul (contDiffAt_const.sub hang)
  have hrow := row_smooth (by norm_num [firstScale] : 0 < firstScale) radial_mem base.height
  have hturn := turn_smooth (by norm_num [firstScale] : 0 < firstScale)
    (by norm_num [secondScale] : 0 < secondScale) base (radial pos, ang pos) radial_mem
  have hh : ContDiffAt ℝ ∞ height pos := by simpa only [Function.comp_def, height] using hrow.comp pos hrad
  have ht : ContDiffAt ℝ ∞ turn pos := by simpa only [Function.comp_def, turn] using hturn.comp pos (hrad.prodMk hang)
  have hdheight := (hrow.derivWithin (m := ∞) (by simp)).comp pos hrad
  have htang : ContDiffAt ℝ ∞ (fun point => deriv (turnField firstScale secondScale base (radial point)) (ang point)) pos := by
    apply partial_smooth (family := fun point arg => turnField firstScale secondScale base (radial point) arg) (input := hang)
    simpa only [Function.comp_def, Function.uncurry_def] using hturn.comp (pos, ang pos)
      ((hrad.comp (pos, ang pos) contDiffAt_fst).prodMk contDiffAt_snd)
  have htrad : ContDiffAt ℝ ∞ (fun point => deriv (fun arg => turnField firstScale secondScale base arg (ang point)) (radial point)) pos := by
    apply partial_smooth (family := fun point arg => turnField firstScale secondScale base arg (ang point)) (input := hrad)
    simpa only [Function.comp_def, Function.uncurry_def] using hturn.comp (pos, radial pos)
      (contDiffAt_snd.prodMk (hang.comp (pos, radial pos) contDiffAt_fst))
  have pp : 0 ≤ prodSq pos := mul_nonneg angular_mem.1.le (sub_nonneg.mpr angular_mem.2.le)
  have hfac : ContDiffAt ℝ ∞ factor pos := (contDiffAt_const.add (hprod.mul (ht.pow 2))).inv
    (by positivity : (1 + prodSq pos * turn pos ^ 2) ≠ 0)
  have hangle : ContDiffAt ℝ ∞ angle pos := contDiffAt_snd.add (((hsin.mul hcos).mul ht).arctan)
  have htangent : ContDiffAt ℝ ∞ tangent pos := by unfold tangent; fun_prop
  have hslope : ContDiffAt ℝ ∞ slope pos := by
    change ContDiffAt ℝ ∞ (fun point => deriv (radialRowAt firstScale base.height) (radial point)) pos at hdheight
    unfold slope
    fun_prop
  have hray : ContDiffAt ℝ ∞ ray pos := by unfold ray; apply vec4 <;> fun_prop
  have hnormal : ContDiffAt ℝ ∞ normal pos := by unfold normal; apply vec4 <;> fun_prop
  have ray_ne : ray pos ≠ 0 := by
    intro hz
    have zero : radius pos = 0 := congrArg (fun vec : Vec 4 => vec 0) hz
    change 0 < radius pos ^ 2 ∧ _ at radial_mem
    simp [zero] at radial_mem
  have normal_ne : normal pos ≠ 0 := by
    intro hz
    have tan_zero : tangent pos = 0 := congrArg (fun vec : Vec 4 => vec 3) hz
    have prod_zero : -3 * radial pos * cosn pos * height pos = 0 := congrArg (fun vec : Vec 4 => vec 1) hz
    have height_zero := (mul_eq_zero.mp prod_zero).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) radial_mem.1.ne') cos_ne)
    have slope_zero : slope pos = 0 := by simp [slope, tan_zero, height_zero]
    change 0 < _ * tangent pos ^ 2 + radial pos ^ 2 * ((1 - radial pos) * ang pos * slope pos ^ 2 +
      9 * (1 - ang pos) * height pos ^ 2) at base_pos
    simp [tan_zero, slope_zero, height_zero] at base_pos
  exact (rotate_smooth hangle (((hray.norm ℝ ray_ne).inv (norm_ne_zero_iff.mpr ray_ne)).smul hray)).prodMk
    (rotate_smooth hangle (((hnormal.norm ℝ normal_ne).inv (norm_ne_zero_iff.mpr normal_ne)).smul hnormal))

end Cartan.MovingFoldedFrameSmooth
