import Cartan.Lib.FittedSquareModel
import Cartan.Lib.FoldedSliceFieldRegularity

noncomputable section

open Set

namespace Cartan.FittedSquareDifferentials

open FoldedSlice FittedSquareModel FittedSquareLevels

variable {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space] {site : space}
  {rad ang : space → ℝ} {order : WithTop ℕ∞}

@[fun_prop] private theorem native_diff (scale : ℝ) (pos : 0 < scale) (diff : ContDiffAt ℝ order rad site)
    (mem : rad site ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ order (fun arg => native scale (rad arg)) site :=
  diff.div (contDiffAt_const.add (contDiffAt_const.mul diff)) (stretch_positive pos mem).ne'

@[fun_prop] private theorem row_diff (scale : ℝ) (row : List ℚ) (pos : 0 < scale)
    (diff : ContDiffAt ℝ order rad site) (mem : rad site ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ order (fun arg => radialRowAt scale row (rad arg)) site := by
  unfold radialRowAt
  fun_prop (disch := assumption)

@[fun_prop] private theorem height_diff (base : FoldedBase) (diff : ContDiffAt ℝ order rad site)
    (mem : rad site ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ order (fun arg => heightAt base (rad arg)) site :=
  row_diff _ _ (by norm_num [firstScale]) diff mem

@[fun_prop] private theorem turning_diff (base : FoldedBase) (diff : ContDiffAt ℝ order rad site)
    (angles : ContDiffAt ℝ order ang site) (mem : rad site ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ order (fun arg => turning base (rad arg) (ang arg)) site := by
  have hf : 0 < firstScale := by norm_num [firstScale]
  have hs : 0 < secondScale := by norm_num [secondScale]
  unfold turning turnField
  fun_prop (disch := assumption)

private theorem extendedAngle_diff (data : MovingData) (param : ℝ) (diff : ContDiffAt ℝ 2 rad site)
    (angles : ContDiffAt ℝ 2 ang site) (mem : rad site ∈ Ioc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg => extendedAngle data param (rad arg) (ang arg)) site := by
  have hm : rad site ∈ Icc (0:ℝ) 1 := ⟨mem.1.le, mem.2⟩
  have hf : 0 < firstScale := by norm_num [firstScale]
  have hs : 0 < secondScale := by norm_num [secondScale]
  have hz : 0 < splineScale := by norm_num [splineScale]
  have spos : native secondScale (rad site) ≠ 0 := (div_pos mem.1 (stretch_positive hs hm)).ne'
  have zpos : native splineScale (rad site) ≠ 0 := (div_pos mem.1 (stretch_positive hz hm)).ne'
  have spl (index : Fin 525) : ContDiffAt ℝ 2 (fun arg => ClampedSplineExtension.extension 511 13 index.val
      (native splineScale (rad arg))) site :=
    ((ClampedSplineSmoothing.extension_approximable 511 index.val le_rfl).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)).contDiffAt.comp
      site (native_diff _ hz diff hm)
  have seed : ContDiffAt ℝ 2 (fun arg => seedAngle firstScale secondScale data.seed (rad arg) (ang arg)) site := by
    unfold seedAngle
    fun_prop (disch := assumption)
  have rows (band : Fin 96) : ContDiffAt ℝ 2 (fun arg => ∑ index : Fin 525,
      ClampedSplineExtension.extension 511 13 index.val (native splineScale (rad arg)) *
        (fitControl data.profile band index param).re) site := by
    exact ContDiffAt.sum (fun index _ => (spl index).mul contDiffAt_const)
  exact seed.add ((((native_diff _ hz diff hm).sqrt zpos).pow 3).mul
    (ContDiffAt.sum (fun band _ => (legendre_regular (2*band.val+1) angles).mul (rows band))))

private theorem base_data_diff (base : FoldedBase) (diff : ContDiffAt ℝ 2 rad site) (angles : ContDiffAt ℝ 2 ang site)
    (mem : rad site ∈ Icc (0:ℝ) 1) (angs : ang site ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg => tangentAt base (rad arg) (ang arg)) site ∧
    ContDiffAt ℝ 2 (fun arg => slopeAt base (rad arg) (ang arg)) site := by
  have dt : ContDiffAt ℝ 2 (fun arg => turning base (rad arg) (ang arg)) site := turning_diff base diff angles mem
  have dh : ContDiffAt ℝ 2 (fun arg => heightAt base (rad arg)) site := height_diff base diff mem
  have pos := mul_nonneg (mul_nonneg angs.1 (sub_nonneg.mpr angs.2)) (sq_nonneg (turning base (rad site) (ang site)))
  have dg : ContDiffAt ℝ 2 (fun arg => gain base (rad arg) (ang arg)) site := by
    unfold gain
    fun_prop (disch := first | assumption | linarith)
  let pair := (rad site, ang site)
  have ha : ContDiffAt ℝ (2+1) (Function.uncurry (fun pos : ℝ × ℝ => turning base pos.1)) (pair, pair.2) :=
    turning_diff base (by fun_prop) (by fun_prop) mem
  have hrad : ContDiffAt ℝ (2+1) (Function.uncurry (fun (pos : ℝ × ℝ) arg => turning base arg pos.2)) (pair, pair.1) :=
    turning_diff base (by fun_prop) (by fun_prop) mem
  have da : ContDiffAt ℝ 2 (fun pos : ℝ × ℝ => deriv (turning base pos.1) pos.2) pair := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (ha.fderiv_succ (g := Prod.snd) (by fun_prop)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have dr : ContDiffAt ℝ 2 (fun pos : ℝ × ℝ => deriv (fun arg => turning base arg pos.2) pos.1) pair := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hrad.fderiv_succ (g := Prod.fst) (by fun_prop)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have dangular := da.comp site (diff.prodMk angles)
  change ContDiffAt ℝ 2 (fun arg => deriv (turning base (rad arg)) (ang arg)) site at dangular
  have dradial := dr.comp site (diff.prodMk angles)
  change ContDiffAt ℝ 2 (fun arg => deriv (fun value => turning base value (ang arg)) (rad arg)) site at dradial
  have hh : ContDiffAt ℝ (2+1) (heightAt base) (rad site) := height_diff base contDiffAt_id mem
  have dheight : ContDiffAt ℝ 2 (fun arg => deriv (heightAt base) (rad arg)) site :=
    (hh.derivWithin (m := 2) (by norm_num)).comp site diff
  have tangent : ContDiffAt ℝ 2 (fun arg => tangentAt base (rad arg) (ang arg)) site := by
    unfold tangentAt
    fun_prop (disch := assumption)
  refine ⟨tangent, ?_⟩
  unfold slopeAt
  fun_prop (disch := assumption)

theorem regular {data : MovingData} {param : ℝ} (tube : Folded.BufferedTube data param)
    {point : ℝ × ℝ} (mem : point.1 ∈ Ioc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => axialFactor data param arg.1 arg.2) point ∧
    ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => raw data param arg.1 arg.2) point := by
  let sine := fun arg : ℝ × ℝ => Real.sin (3*arg.2)
  let cosine := fun arg : ℝ × ℝ => Real.cos (3*arg.2)
  let factors := fun arg : ℝ × ℝ => baseFactors firstScale secondScale data.base arg.1 (sine arg ^ 2)
  have hm : point.1 ∈ Icc (0:ℝ) 1 := ⟨mem.1.le, mem.2⟩
  have hsin : ContDiffAt ℝ 2 sine point := by dsimp [sine]; fun_prop
  have hcos : ContDiffAt ℝ 2 cosine point := by dsimp [cosine]; fun_prop
  have hrad : ContDiffAt ℝ 2 (@Prod.fst ℝ ℝ) point := contDiffAt_fst
  have hang := hsin.pow 2
  have hasq := square_mem (sine point) (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have hAngle := extendedAngle_diff data param hrad hsin mem
  have hheight := height_diff data.base hrad hm
  have hturning := turning_diff data.base hrad hang hm
  have rotation : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => arg.2 + Real.arctan
      (sine arg * cosine arg * turning data.base arg.1 (sine arg ^ 2))) point :=
    contDiffAt_snd.add (((hsin.mul hcos).mul hturning).arctan)
  obtain ⟨htan, hslope⟩ := base_data_diff data.base hrad hang hm hasq
  have hRay : ContDiffAt ℝ 2 (fun arg => (factors arg).1) point := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => 1 + arg.1^3 * (sine arg)^2 * heightAt data.base arg.1^2) point
    fun_prop (disch := assumption)
  have hNorm : ContDiffAt ℝ 2 (fun arg => (factors arg).2.1) point := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => (factors arg).1 * tangentAt data.base arg.1 (sine arg ^ 2)^2 +
      arg.1^2 * ((1-arg.1)*(sine arg ^ 2)*slopeAt data.base arg.1 (sine arg ^ 2)^2 +
        9*(1-sine arg^2)*heightAt data.base arg.1^2)) point
    fun_prop (disch := assumption)
  have hAxial : ContDiffAt ℝ 2 (fun arg => (factors arg).2.2) point := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => -heightAt data.base arg.1 * tangentAt data.base arg.1 (sine arg^2) -
      slopeAt data.base arg.1 (sine arg^2)) point
    fun_prop (disch := assumption)
  have rayPos : 0 < (factors point).1 := by
    change 0 < 1 + point.1^3 * sine point ^ 2 * heightAt data.base point.1^2
    have := mem.1; positivity
  have normPos : 0 < (factors point).2.1 := (radial_facts tube point.2 hm).1
  have left : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => rayWeight data param arg.1 arg.2) point :=
    hAngle.cos.div (hRay.sqrt rayPos.ne') (Real.sqrt_pos.mpr rayPos).ne'
  have right : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => normalWeight data param arg.1 arg.2) point :=
    hAngle.sin.div (hNorm.sqrt normPos.ne') (Real.sqrt_pos.mpr normPos).ne'
  have hsqrt := hrad.sqrt mem.1.ne'
  constructor
  · exact left.add (((right.mul (hsqrt.pow 3)).mul hsin).mul hAxial)
  · apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index <;> simp [raw] <;>
      fun_prop (disch := assumption)

end Cartan.FittedSquareDifferentials
