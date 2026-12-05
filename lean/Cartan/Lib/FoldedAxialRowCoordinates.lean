import Cartan.Lib.FoldedRadialRowSection
import Cartan.Lib.FoldedRadialRowCollars
import Cartan.Lib.FoldedLabelReflection
import Cartan.Lib.FoldedRoundSectionRegularity
import Cartan.Lib.FoldedSmoothSquareInverse

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedAxialRowCoordinates

open Folded FoldedCenterPreparation FoldedSquareInverse FoldedSmoothSquareInverse FoldedRoundSectionRegularity
open FoldedSlice FoldedRadialRowModel

def axialFactor (data : MovingData) (rows : BandRows) (radial label : ℝ) := scale data (rowState rows radial label)

def modelSquare (data : MovingData) (rows : BandRows) (radial label : ℝ) := (1 - radial) * (axialFactor data rows radial label) ^ 2

def chamberLabel (label : ℝ) := Real.arcsin |Real.sin (3 * label)| / 3

theorem chamberLabel_mem (label : ℝ) : chamberLabel label ∈ Icc (0 : ℝ) (Real.pi / 6) := by
  exact ⟨div_nonneg (Real.arcsin_nonneg.mpr (abs_nonneg _)) (by norm_num),
    by unfold chamberLabel; linarith [Real.arcsin_le_pi_div_two |Real.sin (3 * label)|]⟩

theorem chamberLabel_signed (label : ℝ) : chamberLabel label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) :=
  ⟨le_trans (by linarith [Real.pi_pos]) (chamberLabel_mem label).1, (chamberLabel_mem label).2⟩

theorem chamberLabel_sine (label : ℝ) : Real.sin (3 * chamberLabel label) = |Real.sin (3 * label)| := by
  unfold chamberLabel
  rw [show 3 * (Real.arcsin |Real.sin (3 * label)| / 3) = Real.arcsin |Real.sin (3 * label)| by ring]
  exact Real.sin_arcsin (by linarith [abs_nonneg (Real.sin (3 * label))])
    (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)

theorem factors_positive {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) (label : ℝ) :
    0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3 * label)^2)).2.1 := by
  simpa only [chamberLabel_sine, sq_abs] using
    (tube.radial (chamberLabel label) (chamberLabel_mem label) radial hr).1

theorem axialFactor_chamber (data : MovingData) (rows : BandRows) (radial label : ℝ) :
    axialFactor data rows radial (chamberLabel label) = axialFactor data rows radial label := by
  unfold axialFactor scale angle rowState
  dsimp only
  rw [chamberLabel_sine]
  rcases le_total 0 (Real.sin (3 * label)) with pos | neg
  · rw [abs_of_nonneg pos]
  · simp only [abs_of_nonpos neg, neg_sq, FoldedLabelReflection.seed_neg, legendre_odd_neg, neg_mul,
      Finset.sum_neg_distrib, mul_neg, ← neg_add, Real.cos_neg, Real.sin_neg, neg_neg]

theorem modelSquare_eq (data : MovingData) (rows : BandRows) {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) (label : ℝ) :
    modelSquare data rows radial label = axialSquare (roundSection data rows) label radial :=
  (FoldedRadialRowSection.axial_sq_eq data rows label hr).symm

theorem modelSquare_chamber (data : MovingData) (rows : BandRows) {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) (label : ℝ) :
    modelSquare data rows radial label = axialSquare (roundSection data rows) (chamberLabel label) radial := by
  rw [← modelSquare_eq data rows hr]
  simp only [modelSquare, axialFactor_chamber]

theorem axialFactor_positive {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {radial : ℝ} (hr : radial ∈ Ioc (0 : ℝ) 1) (label : ℝ) : 0 < axialFactor data rows radial label := by
  rw [← axialFactor_chamber data rows radial label]
  rcases hr.2.lt_or_eq with less | rfl
  · have hp := (buffer.radial _ (chamberLabel_signed label)).2.2.1 radial ⟨hr.1, less⟩
    change 0 < FoldedRadialRowSection.axial data rows _ radial at hp
    rw [FoldedRadialRowSection.axial_eq data rows _ ⟨hr.1.le, hr.2⟩] at hp
    exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (sub_pos.mpr less))).mp hp
  · have inCap : FoldedRadialRowCollars.InCap 1 := by
      right
      simp only [native, stretch, mul_one, add_sub_cancel, div_one]
      have positive := (ClampedKnotGeometry.caps (index := 14) (by decide) (by decide)).1
      change 1 - clampedKnot 512 14 / 2 < _
      linarith
    unfold axialFactor
    rw [FoldedRadialRowCollars.cap_states_eq cap (right_mem_Icc.mpr zero_le_one) inCap,
      FoldedRadialRowSection.fitted_scale]
    exact (tube.radial _ (chamberLabel_mem label) 1 (right_mem_Icc.mpr zero_le_one)).2.1

theorem axialFactor_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) {radial : ℝ} (hr : radial ∈ Ioc (0 : ℝ) 1) (label : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (axialFactor data rows)) (radial, label) := by
  let point := (radial, label)
  let sine := fun arg : ℝ × ℝ => Real.sin (3 * arg.2)
  let angular := fun arg => sine arg ^ 2
  let factors := fun arg : ℝ × ℝ => baseFactors firstScale secondScale data.base arg.1 (angular arg)
  let alpha := fun arg : ℝ × ℝ => angle data (rowState rows arg.1 arg.2)
  have hsine : ContDiffAt ℝ ∞ sine point := by unfold sine; fun_prop
  have hs := hsine.pow 2
  have ha : ContDiffAt ℝ ∞ alpha point := angle_smooth data rows (fun band => (cap band).1) contDiffAt_fst hsine hr
  have hm : angular point ∈ Icc (0 : ℝ) 1 := square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have hh := height_smooth data.base (site := point) contDiffAt_fst hr
  have ht := tangent_smooth data.base (site := point) contDiffAt_fst hs hr hm
  have hsl := slope_smooth data.base (site := point) contDiffAt_fst hs hr hm
  have ray : ContDiffAt ℝ ∞ (fun arg => (factors arg).1) point := by
    change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => 1 + arg.1 ^ 3 * angular arg * heightAt data.base arg.1 ^ 2) point
    fun_prop (disch := assumption)
  have norm : ContDiffAt ℝ ∞ (fun arg => (factors arg).2.1) point := by
    change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => (factors arg).1 * tangentAt data.base arg.1 (angular arg) ^ 2 +
      arg.1 ^ 2 * ((1-arg.1)*angular arg*slopeAt data.base arg.1 (angular arg)^2 + 9*(1-angular arg)*heightAt data.base arg.1^2)) point
    fun_prop (disch := assumption)
  have axial : ContDiffAt ℝ ∞ (fun arg => (factors arg).2.2) point := by
    change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => -heightAt data.base arg.1 * tangentAt data.base arg.1 (angular arg) -
      slopeAt data.base arg.1 (angular arg)) point
    fun_prop (disch := assumption)
  have rayPos : 0 < (factors point).1 := by
    change 0 < 1 + radial^3 * (Real.sin (3*label))^2 * (heightAt data.base radial)^2
    have := hr.1
    positivity
  have normPos : 0 < (factors point).2.1 := factors_positive tube ⟨hr.1.le, hr.2⟩ label
  have hnum := ray.sqrt rayPos.ne'
  have hden := norm.sqrt normPos.ne'
  have rootRad : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => √arg.1) point := contDiffAt_fst.sqrt hr.1.ne'
  exact (ha.cos.div hnum (Real.sqrt_pos.mpr rayPos).ne').add
    ((((ha.sin.mul (rootRad.pow 3)).mul hsine).mul axial).div hden (Real.sqrt_pos.mpr normPos).ne')

end Cartan.FoldedAxialRowCoordinates
