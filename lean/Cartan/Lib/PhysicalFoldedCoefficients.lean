import Cartan.Lib.FoldedBindingAmbient
import Cartan.Lib.FittedSquareModel

noncomputable section

open Polynomial Finset Set
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalFoldedCoefficients

open FoldedBindingPolynomials
open FoldedSlice (rayVec normalVec)
open FoldedBindingFrame (meridian parameters squarePos rotate_add)

def heightAt (center : PhysicalCenter) := radialRowAt center.baseStretch center.base.height

def turning (center : PhysicalCenter) := turnField center.baseStretch center.turnStretch center.base

def gain (center : PhysicalCenter) (radial square : ℝ) :=
  (1 + square * (1 - square) * turning center radial square ^ 2)⁻¹

def tangentAt (center : PhysicalCenter) (radial square : ℝ) :=
  1 + gain center radial square * (3 * (1 - 2 * square) * turning center radial square +
    6 * (square * (1 - square)) * deriv (turning center radial) square)

def slopeAt (center : PhysicalCenter) (radial square : ℝ) :=
  -(3 * heightAt center radial + 2 * radial * deriv (heightAt center) radial) * tangentAt center radial square +
    6 * radial * (1 - square) * deriv (fun value => turning center value square) radial *
      heightAt center radial * gain center radial square

def rotAngle (center : PhysicalCenter) (beta label : ℝ) := label +
  Real.arctan (Real.sin (3 * label) * Real.cos (3 * label) *
    turning center (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2))

def baseRay (center : PhysicalCenter) (beta label : ℝ) := rayVec (Real.sin beta) (Real.cos beta)
  (Real.sin (3 * label)) (heightAt center (Real.sin beta ^ 2))

def baseNormal (center : PhysicalCenter) (beta label : ℝ) :=
  let radial := Real.sin beta ^ 2
  let sine := Real.sin (3 * label)
  normalVec (Real.sin beta) (Real.cos beta) sine (Real.cos (3 * label)) (heightAt center radial)
    (tangentAt center radial (sine^2)) (slopeAt center radial (sine^2))

def Valid (center : PhysicalCenter) (radial : ℝ) : Prop :=
  stretch center.baseStretch radial ≠ 0 ∧ stretch center.turnStretch radial ≠ 0

theorem valid_of_bounds {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {radial : ℝ} (member : radial ∈ Icc (0 : ℝ) 1) : Valid center radial :=
  ⟨(FittedSquareModel.stretch_positive (by exact_mod_cast bounds.1.1) member).ne',
   (FittedSquareModel.stretch_positive (by exact_mod_cast bounds.1.2.1) member).ne'⟩

theorem row_smooth {scale radial : ℝ} (den : stretch scale radial ≠ 0) (coeff : List ℚ) :
    ContDiffAt ℝ ∞ (radialRowAt scale coeff) radial := by
  have hn : ContDiffAt ℝ ∞ (native scale) radial := contDiffAt_id.div (by unfold stretch; fun_prop) den
  have hc := MovingSplineSpans.cheb_smooth
  unfold radialRowAt
  fun_prop

def factor (center : PhysicalCenter) (pos : ℝ × ℝ) :=
  ∑ band : Fin 16, (stretch center.turnStretch pos.1)⁻¹ ^ (3*band.val+3) *
    radialRowAt center.baseStretch (center.base.turn band) pos.1 * homogeneous band.val (turnPoly band.val).coeff pos

theorem turning_eq (center : PhysicalCenter) (radial arg : ℝ) :
    turning center radial arg = radial^3 * factor center (radial,radial^3*arg) := by
  unfold turning turnField factor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro band _
  dsimp only
  rw [homogeneous_eq, ← eval_eq_sum_range' (Nat.lt_succ_of_le (turnPoly_degree band.val)), turnPoly_eval]
  simp only [native, div_eq_mul_inv, mul_pow, pow_add]
  ring

theorem factor_smooth (center : PhysicalCenter) (pos : ℝ × ℝ) (valid : Valid center pos.1) :
    ContDiffAt ℝ ∞ (factor center) pos := by
  have hs := valid.2
  have hstretch : ContDiff ℝ ∞ (stretch center.turnStretch) := by unfold stretch; fun_prop
  have hr (band : Fin 16) := (row_smooth valid.1 (center.base.turn band)).comp pos contDiffAt_fst
  have hh := homogeneous_smooth
  unfold factor
  fun_prop (disch := assumption)

def partialR (center : PhysicalCenter) (pos : ℝ × ℝ) := fderiv ℝ (factor center) pos (1,0)
def partialQ (center : PhysicalCenter) (pos : ℝ × ℝ) := fderiv ℝ (factor center) pos (0,1)

private theorem partials (center : PhysicalCenter) (radial arg : ℝ) (valid : Valid center radial) :
    let pos := (radial,radial^3*arg)
    deriv (turning center radial) arg = radial^6 * partialQ center pos ∧
    deriv (fun val => turning center val arg) radial =
      radial^2 * (3 * factor center pos + radial * partialR center pos + 3 * pos.2 * partialQ center pos) := by
  let pos := (radial,radial^3*arg)
  let grad := fderiv ℝ (factor center) pos
  have hh : HasFDerivAt (factor center) grad pos := ((factor_smooth center pos valid).differentiableAt (by simp)).hasFDerivAt
  have hq : HasDerivAt (fun val => (radial,radial^3*val)) (0,radial^3) arg := by
    convert (hasDerivAt_const arg radial).prodMk ((hasDerivAt_id arg).const_mul (radial^3)) using 1 <;> simp
  have hr : HasDerivAt (fun val : ℝ => (val,val^3*arg)) (1,3*radial^2*arg) radial := by
    convert (hasDerivAt_id radial).prodMk (((hasDerivAt_id radial).pow 3).mul_const arg) using 1 <;> simp
  have decomp (dr dq : ℝ) : grad (dr,dq) = dr * partialR center pos + dq * partialQ center pos := by
    rw [show (dr,dq) = dr • ((1:ℝ), (0:ℝ)) + dq • ((0:ℝ),(1:ℝ)) by simp]
    rw [map_add, map_smul, map_smul]; rfl
  constructor
  · rw [show turning center radial = fun val => radial^3 * factor center (radial,radial^3*val) from funext (turning_eq center radial)]
    have calcDeriv := ((hh.comp_hasDerivAt (f := fun val => (radial,radial^3*val)) arg hq).const_mul (radial^3)).deriv
    change deriv (fun val => radial^3 * factor center (radial,radial^3*val)) arg = _ at calcDeriv
    rw [calcDeriv, decomp]; dsimp [pos]; ring
  · simp_rw [turning_eq]
    have calcDeriv := (((hasDerivAt_id radial).pow 3).mul (hh.comp_hasDerivAt (f := fun val => (val,val^3*arg)) radial hr)).deriv
    change deriv (fun val => val^3 * factor center (val,val^3*arg)) radial = _ at calcDeriv
    rw [calcDeriv, decomp]; dsimp [pos]; ring

def gainExt (center : PhysicalCenter) (pos : ℝ × ℝ) := (1 + pos.2 * (pos.1^3-pos.2) * factor center pos ^ 2)⁻¹

def tangentExt (center : PhysicalCenter) (pos : ℝ × ℝ) := 1 + gainExt center pos *
  (3*(pos.1^3-2*pos.2)*factor center pos + 6*pos.2*(pos.1^3-pos.2)*partialQ center pos)

def slopeFactor (center : PhysicalCenter) (pos : ℝ × ℝ) :=
  -2 * deriv (heightAt center) pos.1 * tangentExt center pos + heightAt center pos.1 * gainExt center pos *
    (9*pos.1^2*factor center pos + 6*(pos.1^3-pos.2)*partialR center pos)

theorem gains (center : PhysicalCenter) (radial arg : ℝ) :
    gain center radial arg = gainExt center (radial,radial^3*arg) := by
  simp only [gain, turning_eq, gainExt]; congr 1; ring

theorem tangents (center : PhysicalCenter) (radial arg : ℝ) (valid : Valid center radial) :
    tangentAt center radial arg = tangentExt center (radial,radial^3*arg) := by
  rw [tangentAt, (partials center radial arg valid).1, gains, turning_eq, tangentExt]
  dsimp only; ring

theorem slopes (center : PhysicalCenter) (radial arg : ℝ) (valid : Valid center radial) :
    slopeAt center radial arg = -3 * heightAt center radial + radial * slopeFactor center (radial,radial^3*arg) := by
  rw [slopeAt, tangents center radial arg valid, (partials center radial arg valid).2, gains,
    slopeFactor, tangentExt]
  dsimp only; ring

theorem smooth_fields (center : PhysicalCenter) (pos : ℝ × ℝ) (valid : Valid center pos.1)
    (positive : 0 < 1 + pos.2 * (pos.1^3-pos.2) * factor center pos ^ 2) :
    ContDiffAt ℝ ∞ (factor center) pos ∧ ContDiffAt ℝ ∞ (gainExt center) pos ∧
    ContDiffAt ℝ ∞ (tangentExt center) pos ∧ ContDiffAt ℝ ∞ (slopeFactor center) pos := by
  have hf := factor_smooth center pos valid
  have hp := hf.fderiv_right (m := ∞) (by simp)
  have hr : ContDiffAt ℝ ∞ (partialR center) pos := hp.clm_apply contDiffAt_const
  have hq : ContDiffAt ℝ ∞ (partialQ center) pos := hp.clm_apply contDiffAt_const
  have hg : ContDiffAt ℝ ∞ (gainExt center) pos := by unfold gainExt; fun_prop (disch := exact positive.ne')
  have ht : ContDiffAt ℝ ∞ (tangentExt center) pos := by unfold tangentExt; fun_prop
  have hh : ContDiffAt ℝ ∞ (heightAt center) pos.1 := row_smooth valid.1 _
  have hd : ContDiffAt ℝ ∞ (deriv (heightAt center)) pos.1 :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  refine ⟨hf, hg, ht, ?_⟩
  unfold slopeFactor; fun_prop

def cosTurn (center : PhysicalCenter) (pos : ℝ × ℝ) :=
  (√(1 + pos.2^2 * (pos.1^3 - pos.2^2) * factor center (squarePos pos)^2))⁻¹

def ray (center : PhysicalCenter) (pos : ℝ × ℝ) : Vec 4 :=
  let turn := factor center (squarePos pos)
  let amp := cosTurn center pos
  !₂[(1-pos.2^2*turn)*amp, pos.1*pos.2*turn*amp, 1, pos.2*heightAt center pos.1]

def normal (center : PhysicalCenter) (pos : ℝ × ℝ) : Vec 4 :=
  let turn := factor center (squarePos pos)
  let amp := cosTurn center pos
  let height := heightAt center pos.1
  let tangent := tangentExt center (squarePos pos)
  let corr := slopeFactor center (squarePos pos)
  let slope := -3*height + pos.1*corr
  let diff := corr - height*tangent - slope
  let mer := -3*height + pos.1*diff
  !₂[pos.2*((1-pos.2^2*turn)*diff + 3*pos.1^2*height*turn)*amp,
    (-3*height + pos.2^2*mer*turn)*amp, pos.2*(-height*tangent-slope), tangent]

private theorem square_parameters (beta label : ℝ) : squarePos (parameters beta label) =
    (Real.sin beta^2,(Real.sin beta^2)^3 * Real.sin (3*label)^2) := by
  apply Prod.ext <;> dsimp [parameters, squarePos] <;> ring

private theorem trig_turn (center : PhysicalCenter) (beta label : ℝ) :
    let radius := Real.sin beta
    let sine := Real.sin (3*label)
    let cosine := Real.cos (3*label)
    let turn := turning center (radius^2) (sine^2)
    let pos := parameters beta label
    Real.cos (Real.arctan (sine * cosine * turn)) = cosTurn center pos ∧
    Real.sin (Real.arctan (sine * cosine * turn)) = sine * cosine * (radius^2)^3 *
      factor center (squarePos pos) * cosTurn center pos := by
  dsimp only
  rw [turning_eq, ← square_parameters, Real.cos_arctan, Real.sin_arctan]
  have sqeq : (Real.sin (3*label) * Real.cos (3*label) * ((Real.sin beta^2)^3 *
      factor center (squarePos (parameters beta label))))^2 =
      (parameters beta label).2^2 * ((parameters beta label).1^3 - (parameters beta label).2^2) *
        factor center (squarePos (parameters beta label))^2 := by
    generalize factor center (squarePos (parameters beta label)) = coeff
    dsimp [parameters]
    linear_combination (Real.sin beta)^12 * Real.sin (3*label)^2 * coeff^2 * Real.sin_sq_add_cos_sq (3*label)
  rw [sqeq]; unfold cosTurn; constructor <;> ring

theorem ray_eq (center : PhysicalCenter) (beta label : ℝ) :
    meridian beta label (ray center (parameters beta label)) = rotateSection (rotAngle center beta label) (baseRay center beta label) := by
  rw [rotAngle, rotate_add, meridian]
  apply congrArg (rotateSection label)
  ext idx
  fin_cases idx <;> simp [ray, rotateSection, baseRay, rayVec, (trig_turn center beta label).1,
    (trig_turn center beta label).2, parameters] <;> ring

set_option maxHeartbeats 1000000 in
theorem normal_eq (center : PhysicalCenter) (beta label : ℝ) (valid : Valid center (Real.sin beta ^ 2)) :
    meridian beta label (normal center (parameters beta label)) = rotateSection (rotAngle center beta label) (baseNormal center beta label) := by
  rw [rotAngle, rotate_add, meridian]
  apply congrArg (rotateSection label)
  simp only [baseNormal, slopes _ _ _ valid, tangents _ _ _ valid, ← square_parameters]
  ext idx
  fin_cases idx <;> simp [normal, rotateSection, normalVec, (trig_turn center beta label).1,
    (trig_turn center beta label).2]
  all_goals
    generalize factor center (squarePos (parameters beta label)) = turn
    generalize cosTurn center (parameters beta label) = amp
    generalize tangentExt center (squarePos (parameters beta label)) = tangent
    generalize slopeFactor center (squarePos (parameters beta label)) = corr
    dsimp only [parameters]
    first | solve | ring | linear_combination -3 * Real.sin beta ^ 8 * Real.sin (3*label) * heightAt center (Real.sin beta^2) * turn * amp * Real.sin_sq_add_cos_sq (3*label)

theorem smooth_pair (center : PhysicalCenter) (pos : ℝ × ℝ) (valid : Valid center pos.1)
    (margin : 0 ≤ pos.1^3 - pos.2^2) : ContDiffAt ℝ ∞ (ray center) pos ∧ ContDiffAt ℝ ∞ (normal center) pos := by
  have positive : 0 < 1 + pos.2^2 * (pos.1^3-pos.2^2) * factor center (squarePos pos)^2 := by positivity
  have ⟨hf, _, ht, hc⟩ := smooth_fields center (squarePos pos) valid positive
  have hs : ContDiff ℝ ∞ squarePos := by unfold squarePos; fun_prop
  have hh : ContDiffAt ℝ ∞ (heightAt center) pos.1 := row_smooth valid.1 _
  have ha : ContDiffAt ℝ ∞ (cosTurn center) pos := by
    unfold cosTurn
    fun_prop (disch := first | exact positive.ne' | exact (Real.sqrt_pos.mpr positive).ne')
  constructor
  · unfold ray; apply MovingFoldedFrameSmooth.vec4 <;> fun_prop
  · unfold normal; apply MovingFoldedFrameSmooth.vec4 <;> fun_prop

end Cartan.PhysicalFoldedCoefficients
