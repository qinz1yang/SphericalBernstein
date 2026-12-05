import Cartan.Lib.ClampedSplineInteriorJets
import Cartan.Lib.CylinderInteriorPartialJets

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.CylinderFoldedScalarJets

private theorem stretch_positive {scale radius : ℝ} (hs : 0 < scale) (hr : radius ∈ Ioo 0 1) :
    0 < stretch scale radius := by
  unfold stretch
  nlinarith [mul_pos hs (sub_pos.mpr hr.2), hr.1]

private theorem native_in {scale radius : ℝ} (hs : 0 < scale) (hr : radius ∈ Ioo 0 1) :
    native scale radius ∈ Ioo 0 1 := by
  have denom := stretch_positive hs hr
  refine ⟨div_pos hr.1 denom, (div_lt_one denom).2 ?_⟩
  unfold stretch; nlinarith [mul_pos hs (sub_pos.mpr hr.2)]

private theorem native_regular {scale radius : ℝ} (hs : 0 < scale) (hr : radius ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (native scale) radius :=
  contDiffAt_id.div (by unfold stretch; fun_prop) (stretch_positive hs hr).ne'

private theorem cheb_regular (order : ℕ) : ContDiff ℝ ∞ (cheb order) := by
  change ContDiff ℝ ∞ (fun x => (Polynomial.Chebyshev.T ℝ (order : ℤ)).eval x)
  simpa [cheb, Polynomial.aeval_def] using (Polynomial.Chebyshev.T ℝ (order : ℤ)).contDiff_aeval (𝕜 := ℝ) ∞

private theorem legendre_regular (order : ℕ) : ContDiff ℝ ∞ (legendre order) := by
  have poly := (Polynomial.shiftedLegendre order).contDiff_aeval (𝕜 := ℝ) ∞
  have domain : ContDiff ℝ ∞ (fun y : ℝ => (1 - y)/2) := by fun_prop
  change ContDiff ℝ ∞ (fun x => (Polynomial.shiftedLegendre order).eval₂ (Int.castRingHom ℝ) ((1-x)/2))
  simpa [legendre, Polynomial.aeval_def, Function.comp_def] using poly.comp domain

private theorem row_regular (coeff : List ℚ) {radius : ℝ} (hr : radius ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (radialRowAt firstScale coeff) radius := by
  have nativeSmooth := native_regular (scale := firstScale) (by norm_num [firstScale]) hr
  unfold radialRowAt
  apply ContDiffAt.sum
  intro idx _
  exact contDiffAt_const.mul ((cheb_regular idx).contDiffAt.comp radius
    ((contDiffAt_const.mul nativeSmooth).sub contDiffAt_const))

private theorem turn_regular (base : FoldedBase) {pos : ℝ × ℝ} (hr : pos.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (turnField firstScale secondScale base)) pos := by
  have nativeSmooth := (native_regular (scale := secondScale) (by norm_num [secondScale]) hr).comp pos contDiffAt_fst
  unfold Function.uncurry turnField
  apply ContDiffAt.sum
  intro band _
  exact ((nativeSmooth.pow _).mul ((row_regular _ hr).comp pos contDiffAt_fst)).mul
    ((cheb_regular band).contDiffAt.comp pos (by fun_prop))

private theorem seed_regular (seed : Seed) {pos : ℝ × ℝ} (hr : pos.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (seedAngle firstScale secondScale seed)) pos := by
  have nativeSmooth := (native_regular (scale := secondScale) (by norm_num [secondScale]) hr).comp pos contDiffAt_fst
  have nonzero := (native_in (scale := secondScale) (by norm_num [secondScale]) hr).1.ne'
  unfold Function.uncurry seedAngle
  apply ((nativeSmooth.sqrt nonzero).pow 3).mul
  apply ContDiffAt.sum
  intro idx _
  exact ((nativeSmooth.pow _).mul ((row_regular _ hr).comp pos contDiffAt_fst)).mul
    ((cheb_regular _).contDiffAt.comp pos contDiffAt_snd)

theorem angle_regular (data : MovingData) (param : ℝ) {pos : ℝ × ℝ} (hr : pos.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ 2 (Function.uncurry (normalAngle data.seed data.profile param)) pos := by
  have scalePos : 0 < splineScale := by norm_num [splineScale]
  have nativeSmooth : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => native splineScale q.1) pos :=
    ((native_regular scalePos hr).comp pos contDiffAt_fst).of_le (by norm_num)
  have nativeMember := native_in scalePos hr
  have coeSmooth : ContDiff ℝ 2 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  unfold Function.uncurry normalAngle
  refine (coeSmooth.contDiffAt.comp pos ((seed_regular data.seed hr).of_le (by norm_num))).add
    ((coeSmooth.contDiffAt.comp pos ((nativeSmooth.sqrt nativeMember.1.ne').pow 3)).mul ?_)
  apply ContDiffAt.sum
  intro band _
  refine (coeSmooth.contDiffAt.comp pos (((legendre_regular _).contDiffAt.comp pos contDiffAt_snd).of_le (by norm_num))).mul ?_
  apply ContDiffAt.sum
  intro idx _
  exact (coeSmooth.contDiffAt.comp pos (((ClampedSplineInteriorJets.basisSpline_contDiffAt
    (by decide : 0 < 512) idx nativeMember).of_le (by norm_num)).comp pos nativeSmooth)).mul contDiffAt_const

def heightAt (base : FoldedBase) (pos : ℝ × ℝ) := radialRowAt firstScale base.height pos.1
def turnAt (base : FoldedBase) := Function.uncurry (turnField firstScale secondScale base)
def productAt (pos : ℝ × ℝ) := pos.2 * (1 - pos.2)
def factorAt (base : FoldedBase) (pos : ℝ × ℝ) := (1 + productAt pos * turnAt base pos ^ 2)⁻¹
def tangentAt (base : FoldedBase) (pos : ℝ × ℝ) :=
  1 + factorAt base pos * (3 * (1 - 2 * pos.2) * turnAt base pos + 6 * productAt pos *
    derivAxis 1 (turnField firstScale secondScale base) pos.1 pos.2)
def slopeAt (base : FoldedBase) (pos : ℝ × ℝ) :=
  -(3 * heightAt base pos + 2 * pos.1 * deriv (radialRowAt firstScale base.height) pos.1) * tangentAt base pos +
    6 * pos.1 * (1-pos.2) * derivAxis 0 (turnField firstScale secondScale base) pos.1 pos.2 *
      heightAt base pos * factorAt base pos

structure BaseRegular (base : FoldedBase) (pos : ℝ × ℝ) : Prop where
  height : ContDiffAt ℝ 2 (heightAt base) pos
  turn : ContDiffAt ℝ 2 (turnAt base) pos
  tangent : ContDiffAt ℝ 2 (tangentAt base) pos
  slope : ContDiffAt ℝ 2 (slopeAt base) pos

theorem base_regular (base : FoldedBase) {pos : ℝ × ℝ} (hr : pos.1 ∈ Ioo 0 1) (hw : pos.2 ∈ Icc 0 1) : BaseRegular base pos := by
  have height : ContDiffAt ℝ 2 (heightAt base) pos := ((row_regular base.height hr).comp pos contDiffAt_fst).of_le (by norm_num)
  have twist := turn_regular base hr
  have turn : ContDiffAt ℝ 2 (turnAt base) pos := twist.of_le (by norm_num)
  have prodSmooth : ContDiffAt ℝ 2 productAt pos := by unfold productAt; fun_prop
  have factor : ContDiffAt ℝ 2 (factorAt base) pos := by
    refine (contDiffAt_const.add (prodSmooth.mul (turn.pow 2))).inv ?_
    have prodNonneg : 0 ≤ productAt pos := mul_nonneg hw.1 (sub_nonneg.mpr hw.2)
    positivity
  have regularAngle := CylinderInteriorPartialJets.axis_regular (order := 2) 1 (twist.of_le (by norm_num))
  have regularRadius := CylinderInteriorPartialJets.axis_regular (order := 2) 0 (twist.of_le (by norm_num))
  have tangent : ContDiffAt ℝ 2 (tangentAt base) pos := by
    unfold tangentAt; exact contDiffAt_const.add (factor.mul (((by fun_prop : ContDiffAt ℝ 2
      (fun q : ℝ × ℝ => 3 * (1-2*q.2)) pos).mul turn).add ((contDiffAt_const.mul prodSmooth).mul regularAngle)))
  have heightSlope := ((row_regular base.height hr).derivWithin (m := 2) (by norm_num)).comp pos contDiffAt_fst
  refine ⟨height, turn, tangent, ?_⟩
  unfold slopeAt
  exact (((contDiffAt_const.mul height).add ((contDiffAt_const.mul contDiffAt_fst).mul heightSlope)).neg.mul tangent).add
    (((((contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_const.sub contDiffAt_snd)).mul regularRadius).mul height).mul factor)

def sinLabel (pos : ℝ × ℝ) := Real.sin (3*pos.2)
def sourceArgs (pos : ℝ × ℝ) := (pos.1, sinLabel pos ^ 2)

theorem target_regular (data : MovingData) {param : ℝ} (chart : closedChart data) (geo : geoParams param)
    {pos : ℝ × ℝ} (hr : pos.1 ∈ Ioo 0 1) (hz : pos.2 ∈ Ioo 0 (Real.pi/6)) :
    ContDiffAt ℝ 2 (Function.uncurry (targetSq data param)) pos := by
  have sinSmooth : ContDiff ℝ 2 sinLabel := by unfold sinLabel; fun_prop
  have argSmooth : ContDiff ℝ 2 sourceArgs := contDiff_fst.prodMk (sinSmooth.pow 2)
  have hw : (sourceArgs pos).2 ∈ Icc 0 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have base := base_regular data.base (pos := sourceArgs pos) hr hw
  have angle := ((angle_regular data param (pos := (pos.1,sinLabel pos)) hr).comp pos
    (contDiffAt_fst.prodMk sinSmooth.contDiffAt))
  have angleRe := Complex.reCLM.contDiff.contDiffAt.comp pos angle
  have height := base.height.comp pos argSmooth.contDiffAt
  have tangent := base.tangent.comp pos argSmooth.contDiffAt
  have slope := base.slope.comp pos argSmooth.contDiffAt
  let ray := fun q : ℝ × ℝ => (baseFactors firstScale secondScale data.base q.1 (sourceArgs q).2).1
  let normal := fun q : ℝ × ℝ => (baseFactors firstScale secondScale data.base q.1 (sourceArgs q).2).2.1
  have raySmooth : ContDiffAt ℝ 2 ray pos := contDiffAt_const.add (((contDiffAt_fst.pow 3).mul
    (sinSmooth.contDiffAt.pow 2)).mul (height.pow 2))
  have normalSmooth : ContDiffAt ℝ 2 normal pos := (raySmooth.mul (tangent.pow 2)).add ((contDiffAt_fst.pow 2).mul
    ((((contDiffAt_const.sub contDiffAt_fst).mul (sinSmooth.contDiffAt.pow 2)).mul (slope.pow 2)).add
    ((contDiffAt_const.mul (contDiffAt_const.sub (sinSmooth.contDiffAt.pow 2))).mul (height.pow 2))))
  have rayPos : 0 < ray pos := by
    change 0 < 1 + pos.1 ^ 3 * sinLabel pos ^ 2 * heightAt data.base (sourceArgs pos) ^ 2
    have := hr.1; positivity
  have normalPos : 0 < normal pos := (chart param geo pos.2 (Ioo_subset_Icc_self hz) pos.1 (Ioo_subset_Icc_self hr)).1
  have scaleSmooth : ContDiffAt ℝ 2 (Function.uncurry (axialScale data param)) pos :=
    (angleRe.cos.div (raySmooth.sqrt rayPos.ne') (Real.sqrt_pos.2 rayPos).ne').add
    ((((angleRe.sin.mul ((contDiffAt_fst.sqrt hr.1.ne').pow 3)).mul sinSmooth.contDiffAt).mul
      ((height.neg.mul tangent).sub slope)).div (normalSmooth.sqrt normalPos.ne') (Real.sqrt_pos.2 normalPos).ne')
  exact (contDiffAt_const.sub contDiffAt_fst).mul (scaleSmooth.pow 2)

end Cartan.CylinderFoldedScalarJets
