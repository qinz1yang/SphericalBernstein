import Cartan.Lib.FoldedMatrixMeridianFormula
import Cartan.Lib.FoldedMatrixAmbientBlocks

noncomputable section

open Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Cartan.FoldedMatrixAmbientLift

open FoldedMatrixAmbientBlocks FoldedMatrixCovariants FoldedMatrixMeridianFormula FoldedMatrixCoefficients

def unitMatrix (dim : ℕ) (point : Vec (dim + 5)) : Mat := ‖sourceFive dim point‖⁻¹ • sourceMatrix dim point

def invariantPair (dim : ℕ) (point : Vec (dim + 5)) : Plane :=
  (‖sourceFive dim point‖, cubic (unitMatrix dim point))

def dilatedVector (data : MovingData) (dim : ℕ) (param : ℝ) (rows : Folded.BandRows)
    (point : Vec (dim + 5)) : Vec (dim + 6) :=
  let pos := invariantPair dim point
  let unit := unitMatrix dim point
  assemble dim ((axialCoeff data rows pos / √param) • sourceAxis dim point,
    radialCoeff data rows pos • unit + transverseCoeff data rows pos • velocity unit, heightCoeff data rows pos)

theorem smooth_dilatedVector (data : MovingData) (dim : ℕ) (param : ℝ) (rows : Folded.BandRows)
    (hrows : ∀ band, ContDiff ℝ ∞ (rows band)) (point : Vec (dim + 5)) (hne : sourceFive dim point ≠ 0)
    (hr : radial (invariantPair dim point) ∈ Ioc 0 1) (hw : angular (invariantPair dim point) ≤ 1)
    (hn : 0 < normalSq data.base (invariantPair dim point)) :
    ContDiffAt ℝ ∞ (dilatedVector data dim param rows) point := by
  have radius : ContDiffAt ℝ ∞ (fun arg => ‖sourceFive dim arg‖) point :=
    (sourceFive dim).contDiff.contDiffAt.norm ℝ hne
  have unit : ContDiffAt ℝ ∞ (unitMatrix dim) point :=
    (radius.inv (norm_ne_zero_iff.mpr hne)).smul (sourceMatrix dim).contDiff.contDiffAt
  have pair : ContDiffAt ℝ ∞ (invariantPair dim) point :=
    radius.prodMk (smooth_cubic.contDiffAt.comp point unit)
  obtain ⟨hfirst, hsecond, haxial, hheight⟩ := coefficients_smooth data rows hrows _ hr hw hn
  have hrad := hfirst.comp point pair
  have htrans := hsecond.comp point pair
  have haxis := haxial.comp point pair
  have ht := hheight.comp point pair
  have hvel := smooth_velocity.contDiffAt.comp point unit
  have hblock := ((haxis.div_const (√param)).smul (sourceAxis dim).contDiff.contDiffAt).prodMk
    (((hrad.smul unit).add (htrans.smul hvel)).prodMk ht)
  exact (assemble dim).contDiff.contDiffAt.comp point hblock

theorem smooth_realization_at (data : MovingData) (dim : ℕ) (param : ℝ) (buffer : Folded.BufferedTube data param)
    (rows : Folded.BandRows) (hrows : ∀ band, ContDiff ℝ ∞ (rows band))
    (lift : Sphere (dim + 4) → Sphere (dim + 5))
    (graph : FoldedOrbitLift.IsMeridianLift (Folded.dilatedSection param (Folded.roundSection data rows)) lift)
    (point : Sphere (dim + 4)) (hne : sourceFive dim point.val ≠ 0) :
    direction (dilatedVector data dim param rows point.val) = (lift point).val ∧
      ContDiffAt ℝ ∞ (fun arg => direction (dilatedVector data dim param rows arg)) point.val := by
  obtain ⟨beta, hb, label, hl, axis, ha, rotation, haxis, hm, hout⟩ := (graph point (lift point)).mp rfl
  have hnorm := norm_source_presentation rotation point hb hm
  have hspos : 0 < Real.sin beta := hnorm ▸ norm_pos_iff.mpr hne
  have hmat : sourceMatrix dim point.val = spin rotation (diagonal
      (Real.sin beta * Real.cos label) (Real.sin beta * Real.sin label)) := congrArg Subtype.val hm
  have hunit : unitMatrix dim point.val = spin rotation (diagonal (Real.cos label) (Real.sin label)) := by
    rw [unitMatrix, hnorm, hmat, ← diagonal_scale, spin_scale, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
  have hpos : invariantPair dim point.val = parameters beta label := by
    unfold invariantPair parameters
    rw [hnorm, hunit, cubic_spin, cubic_diagonal]
  let sectionVec := Folded.roundSection data rows beta label
  let sample : Vec 4 := !₂[sectionVec 0, sectionVec 1, sectionVec 2 / √param, sectionVec 3]
  have hsrc : sourceAxis dim point.val = Real.cos beta • axis := haxis
  have hraw : dilatedVector data dim param rows point.val = act rotation 1 (Folded.meridianPoint axis sample) := by
    dsimp only [dilatedVector]
    rw [hpos, hunit, hsrc, combine_rotated, act_meridian]
    apply congrArg (assemble dim)
    unfold sample sectionVec
    rw [roundSection_formula]
    apply Prod.ext
    · change (_ / √param) • (Real.cos beta • axis) = (Real.cos beta * _ / √param) • axis
      rw [smul_smul]
      congr 1
      ring
    · rfl
  have agree : direction (dilatedVector data dim param rows point.val) = (lift point).val := by
    rw [hraw, ← act_meridian_direction rotation axis ha, hout]
    rfl
  have hvec : dilatedVector data dim param rows point.val ≠ 0 := by
    intro hz
    have hlen := mem_sphere_zero_iff_norm.mp (lift point).property
    rw [← agree, hz] at hlen
    simp [direction] at hlen
  have hr : radial (invariantPair dim point.val) ∈ Ioc 0 1 := by
    rw [hpos]
    refine ⟨sq_pos_of_pos hspos, ?_⟩
    change Real.sin beta ^ 2 ≤ 1
    nlinarith [Real.sin_sq_add_cos_sq beta, sq_nonneg (Real.cos beta)]
  have hw : angular (invariantPair dim point.val) ≤ 1 := by
    rw [hpos]
    change Real.sin (3 * label) ^ 2 ≤ 1
    nlinarith [Real.sin_sq_add_cos_sq (3 * label), sq_nonneg (Real.cos (3 * label))]
  have hn : 0 < normalSq data.base (invariantPair dim point.val) := by
    rw [hpos]
    exact normalSq_positive data buffer hl
  have raw := smooth_dilatedVector data dim param rows hrows point.val hne hr hw hn
  exact ⟨agree, ((raw.norm ℝ hvec).inv (norm_ne_zero_iff.mpr hvec)).smul raw⟩

end Cartan.FoldedMatrixAmbientLift
