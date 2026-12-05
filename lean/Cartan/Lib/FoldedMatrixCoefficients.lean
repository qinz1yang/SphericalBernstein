import Cartan.Lib.MovingFoldedFrameSmooth
import Cartan.Lib.FoldedSmoothCenters

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedMatrixCoefficients

abbrev Plane := ℝ × ℝ

def radial (pos : Plane) := pos.1 ^ 2
def angular (pos : Plane) := pos.2 ^ 2
def productSq (pos : Plane) := angular pos * (1 - angular pos)
def height (base : FoldedBase) (pos : Plane) := radialRowAt firstScale base.height (radial pos)
def turn (base : FoldedBase) (pos : Plane) := turnField firstScale secondScale base (radial pos) (angular pos)
def turnSq (base : FoldedBase) (pos : Plane) := 1 + productSq pos * turn base pos ^ 2
def tangent (base : FoldedBase) (pos : Plane) := 1 + (turnSq base pos)⁻¹ *
  (3 * (1 - 2 * angular pos) * turn base pos + 6 * productSq pos *
    deriv (turnField firstScale secondScale base (radial pos)) (angular pos))
def slope (base : FoldedBase) (pos : Plane) :=
  -(3 * height base pos + 2 * radial pos * deriv (radialRowAt firstScale base.height) (radial pos)) * tangent base pos +
    6 * radial pos * (1 - angular pos) * deriv (fun val => turnField firstScale secondScale base val (angular pos)) (radial pos) *
      height base pos * (turnSq base pos)⁻¹
def meridian (base : FoldedBase) (pos : Plane) :=
  -radial pos * height base pos * tangent base pos + (1 - radial pos) * slope base pos
def axialNormal (base : FoldedBase) (pos : Plane) := -height base pos * tangent base pos - slope base pos
def raySq (base : FoldedBase) (pos : Plane) := 1 + radial pos ^ 3 * angular pos * height base pos ^ 2
def normalSq (base : FoldedBase) (pos : Plane) := raySq base pos * tangent base pos ^ 2 + radial pos ^ 2 *
  ((1 - radial pos) * angular pos * slope base pos ^ 2 + 9 * (1 - angular pos) * height base pos ^ 2)
def rowAngle (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  seedAngle firstScale secondScale data.seed (radial pos) pos.2 + (√(native splineScale (radial pos))) ^ 3 *
    ∑ band : Fin 96, legendre (2 * band.val + 1) pos.2 * rows band (native splineScale (radial pos))
def rayWeight (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  Real.cos (rowAngle data rows pos) * (√(raySq data.base pos))⁻¹
def normalWeight (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  Real.sin (rowAngle data rows pos) * (√(normalSq data.base pos))⁻¹
def along (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  pos.1 * rayWeight data rows pos + radial pos * pos.2 * meridian data.base pos * normalWeight data rows pos
def across (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  -3 * radial pos * height data.base pos * normalWeight data rows pos
def radialCoeff (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  (along data rows pos - pos.2 * (1 - angular pos) * turn data.base pos * across data rows pos) * (√(turnSq data.base pos))⁻¹
def transverseCoeff (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  (pos.2 * turn data.base pos * along data rows pos + across data rows pos) * (√(turnSq data.base pos))⁻¹
def axialCoeff (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  rayWeight data rows pos + pos.1 ^ 3 * pos.2 * axialNormal data.base pos * normalWeight data rows pos
def heightCoeff (data : MovingData) (rows : Folded.BandRows) (pos : Plane) :=
  pos.1 ^ 3 * pos.2 * height data.base pos * rayWeight data rows pos + tangent data.base pos * normalWeight data rows pos

theorem normalSq_eq (base : FoldedBase) (pos : Plane) : normalSq base pos =
    (baseFactors firstScale secondScale base (radial pos) (angular pos)).2.1 := rfl

private theorem native_at {scale val : ℝ} (hs : 0 < scale) (hv : val ∈ Ioc 0 1) :
    ContDiffAt ℝ ∞ (native scale) val ∧ 0 < native scale val := by
  have hpos : 0 < stretch scale val := by
    unfold stretch
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hv.2), hv.1]
  exact ⟨contDiffAt_id.div (by unfold stretch; fun_prop) hpos.ne', div_pos hv.1 hpos⟩

private theorem row_at {val : ℝ} (hv : val ∈ Ioc 0 1) (coeff : List ℚ) :
    ContDiffAt ℝ ∞ (radialRowAt firstScale coeff) val := by
  have hnat := (native_at (by norm_num [firstScale] : 0 < firstScale) hv).1
  have hcheb := MovingSplineSpans.cheb_smooth
  unfold radialRowAt
  fun_prop

private theorem turn_at (base : FoldedBase) (pos : Plane) (hv : pos.1 ∈ Ioc 0 1) :
    ContDiffAt ℝ ∞ (fun pair : Plane => turnField firstScale secondScale base pair.1 pair.2) pos := by
  have hnat := (native_at (by norm_num [secondScale] : 0 < secondScale) hv).1
  have hrow := row_at hv
  have hcheb := MovingSplineSpans.cheb_smooth
  unfold turnField
  fun_prop

theorem coefficients_smooth (data : MovingData) (rows : Folded.BandRows)
    (hrows : ∀ band, ContDiff ℝ ∞ (rows band)) (pos : Plane) (hr : radial pos ∈ Ioc 0 1)
    (hw : angular pos ≤ 1) (hn : 0 < normalSq data.base pos) :
    ContDiffAt ℝ ∞ (radialCoeff data rows) pos ∧ ContDiffAt ℝ ∞ (transverseCoeff data rows) pos ∧
    ContDiffAt ℝ ∞ (axialCoeff data rows) pos ∧ ContDiffAt ℝ ∞ (heightCoeff data rows) pos := by
  let base := data.base
  have hrad : ContDiffAt ℝ ∞ radial pos := by unfold radial; fun_prop
  have hang : ContDiffAt ℝ ∞ angular pos := by unfold angular; fun_prop
  have hprod : ContDiffAt ℝ ∞ productSq pos := by unfold productSq; fun_prop
  have hrow := row_at hr
  have hcheb := MovingSplineSpans.cheb_smooth
  have hleg := MovingSplineSpans.legendre_smooth
  have hsecond := native_at (by norm_num [secondScale] : 0 < secondScale) hr
  have hspline := native_at (by norm_num [splineScale] : 0 < splineScale) hr
  obtain ⟨hsn, hsp⟩ := hsecond
  obtain ⟨hvn, hvp⟩ := hspline
  have hseed : ContDiffAt ℝ ∞ (fun arg : Plane => seedAngle firstScale secondScale data.seed (radial arg) arg.2) pos := by
    unfold seedAngle
    fun_prop (disch := positivity)
  have hangle : ContDiffAt ℝ ∞ (rowAngle data rows) pos := by
    unfold rowAngle
    fun_prop (disch := positivity)
  have hturn := turn_at base (radial pos, angular pos) hr
  have ht : ContDiffAt ℝ ∞ (turn base) pos := by
    change ContDiffAt ℝ ∞ (fun arg => turnField firstScale secondScale base (radial arg) (angular arg)) pos
    simpa only [Function.comp_def] using hturn.comp pos (hrad.prodMk hang)
  have hheight : ContDiffAt ℝ ∞ (height base) pos := (hrow base.height).comp pos hrad
  have hdheight := ((hrow base.height).derivWithin (m := ∞) (by simp)).comp pos hrad
  change ContDiffAt ℝ ∞ (fun arg => deriv (radialRowAt firstScale base.height) (radial arg)) pos at hdheight
  have hda : ContDiffAt ℝ ∞ (fun arg => deriv (turnField firstScale secondScale base (radial arg)) (angular arg)) pos := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg val => turnField firstScale secondScale base (radial arg) val) (input := hang)
    simpa only [Function.comp_def, Function.uncurry_def] using hturn.comp (pos, angular pos)
      ((hrad.comp (pos, angular pos) contDiffAt_fst).prodMk contDiffAt_snd)
  have hdr : ContDiffAt ℝ ∞ (fun arg => deriv (fun val => turnField firstScale secondScale base val (angular arg)) (radial arg)) pos := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg val => turnField firstScale secondScale base val (angular arg)) (input := hrad)
    simpa only [Function.comp_def, Function.uncurry_def] using hturn.comp (pos, radial pos)
      (contDiffAt_snd.prodMk (hang.comp (pos, radial pos) contDiffAt_fst))
  have hp : 0 ≤ productSq pos := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw)
  have htspos : 0 < turnSq base pos := by unfold turnSq; positivity
  have hts : ContDiffAt ℝ ∞ (turnSq base) pos := by unfold turnSq; fun_prop
  have htan : ContDiffAt ℝ ∞ (tangent base) pos := by unfold tangent; fun_prop (disch := positivity)
  have hslope : ContDiffAt ℝ ∞ (slope base) pos := by unfold slope; fun_prop (disch := positivity)
  have hm : ContDiffAt ℝ ∞ (meridian base) pos := by unfold meridian; fun_prop
  have hb : ContDiffAt ℝ ∞ (axialNormal base) pos := by unfold axialNormal; fun_prop
  have hray : ContDiffAt ℝ ∞ (raySq base) pos := by unfold raySq; fun_prop
  have hnorm : ContDiffAt ℝ ∞ (normalSq base) pos := by unfold normalSq; fun_prop
  have hrpos : 0 < raySq base pos := by
    have ha : 0 ≤ angular pos := sq_nonneg _
    have hs := hr.1
    unfold raySq
    positivity
  change 0 < normalSq base pos at hn
  have hwr : ContDiffAt ℝ ∞ (rayWeight data rows) pos := by unfold rayWeight; fun_prop (disch := positivity)
  have hwn : ContDiffAt ℝ ∞ (normalWeight data rows) pos := by unfold normalWeight; fun_prop (disch := positivity)
  have hpar : ContDiffAt ℝ ∞ (along data rows) pos := by unfold along; fun_prop
  have hcross : ContDiffAt ℝ ∞ (across data rows) pos := by unfold across; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold radialCoeff; fun_prop (disch := positivity)
  · unfold transverseCoeff; fun_prop (disch := positivity)
  · unfold axialCoeff; fun_prop
  · unfold heightCoeff; fun_prop

end Cartan.FoldedMatrixCoefficients
