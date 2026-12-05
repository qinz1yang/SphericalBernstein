import Cartan.Lib.FoldedSliceFieldRegularity
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedBufferedTube

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedRoundSectionRegularity

open Folded FoldedCenterPreparation FoldedSlice

theorem partial_smooth {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Field Target} {site : ℝ × ℝ} (regular : ContDiffAt ℝ ∞ (uncurry field) site) (axis : Fin 2) :
    ContDiffAt ℝ ∞ (uncurry (derivAxis axis field)) site := by
  have near := (regular.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)
  let vector : ℝ × ℝ := if axis = 0 then (1, 0) else (0, 1)
  apply ((regular.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := vector))).congr_of_eventuallyEq
  filter_upwards [near] with point hreg
  have hd := (hreg.differentiableAt (by decide)).hasFDerivAt
  by_cases hzero : axis = 0
  · simpa only [Function.comp_def, uncurry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      derivAxis, vector, hzero, ite_true] using
      (hd.comp point.1 (hasFDerivAt_prodMk_left point.1 point.2)).hasDerivAt.deriv
  · simpa only [Function.comp_def, uncurry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      derivAxis, vector, hzero, ite_false] using
      (hd.comp point.2 (hasFDerivAt_prodMk_right point.1 point.2)).hasDerivAt.deriv

private theorem stretch_pos {scale radial : ℝ} (scalePos : 0 < scale) (inside : radial ∈ Ioc (0 : ℝ) 1) :
    0 < stretch scale radial := by
  rcases inside.2.lt_or_eq with interior | rfl
  · exact (native_interior scalePos ⟨inside.1, interior⟩).1
  · simp [stretch]

section Scalar

variable {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
  {rad ang : Dom → ℝ} {site : Dom}

@[fun_prop] private theorem native_smooth (scale : ℝ) (scalePos : 0 < scale) (smooth : ContDiffAt ℝ ∞ rad site)
    (inside : rad site ∈ Ioc (0 : ℝ) 1) : ContDiffAt ℝ ∞ (fun arg => native scale (rad arg)) site :=
  smooth.div (contDiffAt_const.add (contDiffAt_const.mul smooth)) (stretch_pos scalePos inside).ne'

@[fun_prop] private theorem row_smooth (scale : ℝ) (coeff : List ℚ) (scalePos : 0 < scale)
    (smooth : ContDiffAt ℝ ∞ rad site) (inside : rad site ∈ Ioc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun arg => radialRowAt scale coeff (rad arg)) site := by
  unfold radialRowAt
  fun_prop (disch := assumption)

@[fun_prop] theorem height_smooth (base : FoldedBase) (smooth : ContDiffAt ℝ ∞ rad site)
    (inside : rad site ∈ Ioc (0 : ℝ) 1) : ContDiffAt ℝ ∞ (fun arg => heightAt base (rad arg)) site :=
  row_smooth _ _ (by norm_num [firstScale]) smooth inside

@[fun_prop] private theorem turn_smooth (base : FoldedBase) (radSmooth : ContDiffAt ℝ ∞ rad site)
    (angSmooth : ContDiffAt ℝ ∞ ang site) (inside : rad site ∈ Ioc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun arg => turning base (rad arg) (ang arg)) site := by
  have hfirst : 0 < firstScale := by norm_num [firstScale]
  have hsecond : 0 < secondScale := by norm_num [secondScale]
  unfold turning turnField
  fun_prop (disch := assumption)

@[fun_prop] private theorem gain_smooth (base : FoldedBase) (radSmooth : ContDiffAt ℝ ∞ rad site)
    (angSmooth : ContDiffAt ℝ ∞ ang site) (inside : rad site ∈ Ioc (0 : ℝ) 1) (angular : ang site ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun arg => gain base (rad arg) (ang arg)) site := by
  have bound := mul_nonneg (mul_nonneg angular.1 (sub_nonneg.mpr angular.2)) (sq_nonneg (turning base (rad site) (ang site)))
  unfold gain
  fun_prop (disch := first | assumption | linarith)

@[fun_prop] theorem tangent_smooth (base : FoldedBase) (radSmooth : ContDiffAt ℝ ∞ rad site)
    (angSmooth : ContDiffAt ℝ ∞ ang site) (inside : rad site ∈ Ioc (0 : ℝ) 1) (angular : ang site ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun arg => tangentAt base (rad arg) (ang arg)) site := by
  have joint : ContDiffAt ℝ ∞ (uncurry (turning base)) (rad site, ang site) :=
    turn_smooth base contDiffAt_fst contDiffAt_snd inside
  have hd := (partial_smooth joint 1).comp site (radSmooth.prodMk angSmooth)
  change ContDiffAt ℝ ∞ (fun arg => deriv (turning base (rad arg)) (ang arg)) site at hd
  unfold tangentAt
  fun_prop (disch := assumption)

@[fun_prop] theorem slope_smooth (base : FoldedBase) (radSmooth : ContDiffAt ℝ ∞ rad site)
    (angSmooth : ContDiffAt ℝ ∞ ang site) (inside : rad site ∈ Ioc (0 : ℝ) 1) (angular : ang site ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun arg => slopeAt base (rad arg) (ang arg)) site := by
  have joint : ContDiffAt ℝ ∞ (uncurry (turning base)) (rad site, ang site) :=
    turn_smooth base contDiffAt_fst contDiffAt_snd inside
  have hd := (partial_smooth joint 0).comp site (radSmooth.prodMk angSmooth)
  change ContDiffAt ℝ ∞ (fun arg => deriv (fun value => turning base value (ang arg)) (rad arg)) site at hd
  have hh : ContDiffAt ℝ ∞ (heightAt base) (rad site) := height_smooth base contDiffAt_id inside
  have hder : ContDiffAt ℝ ∞ (deriv (heightAt base)) (rad site) := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hh.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have heightDeriv := hder.comp site radSmooth
  unfold slopeAt
  fun_prop (disch := assumption)

theorem angle_smooth (data : MovingData) (rows : BandRows) (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band))
    (radSmooth : ContDiffAt ℝ ∞ rad site) (angSmooth : ContDiffAt ℝ ∞ ang site)
    (inside : rad site ∈ Ioc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun arg => seedAngle firstScale secondScale data.seed (rad arg) (ang arg) +
      (√(native splineScale (rad arg))) ^ 3 * ∑ band : Fin 96,
        legendre (2 * band.val + 1) (ang arg) * rows band (native splineScale (rad arg))) site := by
  have hfirst : 0 < firstScale := by norm_num [firstScale]
  have hsecond : 0 < secondScale := by norm_num [secondScale]
  have hspline : 0 < splineScale := by norm_num [splineScale]
  have npos (scale : ℝ) (hs : 0 < scale) : native scale (rad site) ≠ 0 :=
    (div_pos inside.1 (stretch_pos hs inside)).ne'
  have posSecond := npos _ hsecond
  have posSpline := npos _ hspline
  have row (band : Fin 96) : ContDiffAt ℝ ∞ (fun arg => rows band (native splineScale (rad arg))) site :=
    (smoothRows band).contDiffAt.comp site (native_smooth _ hspline radSmooth inside)
  unfold seedAngle
  fun_prop (disch := assumption)

end Scalar

theorem direction_smooth {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    {dim : ℕ} {vec : Dom → Vec dim} {site : Dom} (smooth : ContDiffAt ℝ ∞ vec site) (nonzero : vec site ≠ 0) :
    ContDiffAt ℝ ∞ (fun arg => direction (vec arg)) site :=
  ((smooth.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul smooth

private theorem rotate_smooth {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    {angle : Dom → ℝ} {vec : Dom → Vec 4} {site : Dom} (ha : ContDiffAt ℝ ∞ angle site) (hv : ContDiffAt ℝ ∞ vec site) :
    ContDiffAt ℝ ∞ (fun arg => rotateSection (angle arg) (vec arg)) site := by
  have slots := (contDiffAt_piLp 2).mp hv
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index <;> simp [rotateSection] <;> fun_prop (disch := assumption)

theorem roundSection_smooth_of_factor (data : MovingData) (rows : BandRows)
    (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band)) (beta label : ℝ) (sineNonzero : Real.sin beta ≠ 0)
    (positive : 0 < (baseFactors firstScale secondScale data.base (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2)).2.1) :
    ContDiffAt ℝ ∞ (uncurry (roundSection data rows)) (beta, label) := by
  let point := (beta, label)
  let rad := fun arg : ℝ × ℝ => Real.sin arg.1 ^ 2
  let sine := fun arg : ℝ × ℝ => Real.sin (3 * arg.2)
  let square := fun arg => sine arg ^ 2
  let base := data.base
  have hr : ContDiffAt ℝ ∞ rad point := contDiffAt_fst.sin.pow 2
  have hw : ContDiffAt ℝ ∞ sine point := by dsimp [sine]; fun_prop
  have hs : ContDiffAt ℝ ∞ square point := hw.pow 2
  have rIn : rad point ∈ Ioc (0 : ℝ) 1 :=
    ⟨sq_pos_of_ne_zero sineNonzero, (square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)).2⟩
  have sIn : square point ∈ Icc (0 : ℝ) 1 := square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have height := height_smooth base hr rIn
  have tangent := tangent_smooth base hr hs rIn sIn
  have slope := slope_smooth base hr hs rIn sIn
  have rot : ContDiffAt ℝ ∞ (uncurry (rotAngle base)) point := by
    change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => arg.2 + Real.arctan
      (sine arg * Real.cos (3 * arg.2) * turning base (rad arg) (square arg))) point
    apply contDiffAt_snd.add (Real.contDiff_arctan.contDiffAt.comp point _)
    fun_prop (disch := assumption)
  have ray : ContDiffAt ℝ ∞ (uncurry (baseRay base)) point := by
    change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => rayVec (Real.sin arg.1) (Real.cos arg.1) (sine arg) (heightAt base (rad arg))) point
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index <;> simp [rayVec] <;> fun_prop (disch := assumption)
  have normal : ContDiffAt ℝ ∞ (uncurry (baseNormal base)) point := by
    change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => normalVec (Real.sin arg.1) (Real.cos arg.1) (sine arg)
      (Real.cos (3 * arg.2)) (heightAt base (rad arg)) (tangentAt base (rad arg) (square arg))
      (slopeAt base (rad arg) (square arg))) point
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index <;> simp [normalVec] <;> fun_prop (disch := assumption)
  have normalNe : baseNormal base beta label ≠ 0 := by
    change 0 < (baseFactors firstScale secondScale base (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2)).2.1 at positive
    rw [← baseNormal_norm_sq] at positive
    exact fun zero => by rw [zero, norm_zero] at positive; norm_num at positive
  have left := rotate_smooth rot (direction_smooth ray (baseRay_ne_zero base beta label))
  have right := rotate_smooth rot (direction_smooth normal normalNe)
  have angle := angle_smooth data rows smoothRows hr hw rIn
  change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => roundSection data rows arg.1 arg.2) point
  simp only [roundSection, frame_eq]
  exact (angle.cos.smul left).add (angle.sin.smul right)

theorem roundSection_smooth (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band)) (beta label : ℝ) (sineNonzero : Real.sin beta ≠ 0)
    (inLabel : label ∈ Icc (0 : ℝ) (Real.pi / 6)) : ContDiffAt ℝ ∞ (uncurry (roundSection data rows)) (beta, label) :=
  roundSection_smooth_of_factor data rows smoothRows beta label sineNonzero
    (tube.radial label inLabel _ (square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _))).1

end Cartan.FoldedRoundSectionRegularity
