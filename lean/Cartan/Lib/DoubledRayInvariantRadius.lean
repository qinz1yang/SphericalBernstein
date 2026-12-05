import Cartan.Lib.FoldedMatrixMeridianFormula
import Cartan.Lib.FoldedSignedAxialSlice

noncomputable section

open Set Filter Function Real
open scoped ContDiff Topology

namespace Cartan.DoubledRayInvariantRadius

open Folded FoldedCenterPreparation FoldedMatrixMeridianFormula FoldedMatrixCoefficients
open FoldedSquareInverse FoldedSmoothSquareInverse FoldedCompactAxialInverse

def domain : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Icc (-(1 : ℝ)) 1

theorem domain_unique : UniqueDiffOn ℝ domain :=
  (uniqueDiffOn_Ico 0 1).prod (uniqueDiffOn_Icc (by norm_num))

def labelOf (wave : ℝ) := arcsin wave / 3

theorem label_mem (wave : ℝ) : labelOf wave ∈ Icc (-(π / 6)) (π / 6) :=
  ⟨by unfold labelOf; linarith [neg_pi_div_two_le_arcsin wave],
   by unfold labelOf; linarith [arcsin_le_pi_div_two wave]⟩

theorem sine_label {wave : ℝ} (valid : wave ∈ Icc (-1 : ℝ) 1) : sin (3 * labelOf wave) = wave := by
  rw [show 3 * labelOf wave = arcsin wave by unfold labelOf; ring, sin_arcsin valid.1 valid.2]

def level (data : MovingData) (rows : BandRows) (radial wave : ℝ) :=
  (1 - radial) * axialCoeff data rows (√radial, wave) ^ 2

theorem level_on_label (data : MovingData) (rows : BandRows) {radial : ℝ}
    (inside : radial ∈ Icc (0 : ℝ) 1) (label : ℝ) :
    level data rows radial (sin (3 * label)) = axialSquare (roundSection data rows) label radial := by
  have sr : √radial ≤ 1 := (sqrt_le_one.mpr inside.2)
  have hs := sin_arcsin (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (sqrt_nonneg radial)) sr
  unfold axialSquare
  rw [roundSection_formula]
  change _ = (cos (arcsin (√radial)) * axialCoeff data rows (sin (arcsin (√radial)), sin (3 * label))) ^ 2
  rw [hs, mul_pow, cos_arcsin, sq_sqrt (by nlinarith [sq_sqrt inside.1, inside.2] : 0 ≤ 1 - √radial ^ 2),
    sq_sqrt inside.1]
  rfl

def radius (data : MovingData) (rows : BandRows) (pos : ℝ × ℝ) : ℝ :=
  sInf {radial ∈ Icc (0 : ℝ) 1 | level data rows radial pos.2 = pos.1}

theorem radius_on_label (data : MovingData) (rows : BandRows) (square label : ℝ) :
    radius data rows (square, sin (3 * label)) = sourceAt (roundSection data rows) (square, label) := by
  apply congrArg sInf
  ext radial
  apply and_congr_right
  intro inside
  rw [level_on_label data rows inside]

theorem radius_facts {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    {pos : ℝ × ℝ} (valid : pos ∈ domain) :
    radius data rows pos ∈ Ioc (0 : ℝ) 1 ∧ level data rows (radius data rows pos) pos.2 = pos.1 := by
  obtain ⟨square, wave⟩ := pos
  obtain ⟨squareIn, waveIn⟩ := valid
  have squared := sq_sqrt squareIn.1
  have rr : radius data rows (square, wave) = source data rows (√square) (labelOf wave) := by
    rw [source, squared, ← radius_on_label, sine_label waveIn]
  obtain ⟨inside, eqn⟩ := source_facts buffer (squared.trans_lt squareIn.2) (labelOf wave)
  rw [rr]
  refine ⟨inside, ?_⟩
  rw [FoldedAxialRowCoordinates.modelSquare_eq data rows ⟨inside.1.le, inside.2⟩, squared,
    ← level_on_label data rows ⟨inside.1.le, inside.2⟩, sine_label waveIn] at eqn
  exact eqn

theorem coeffs_at {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) {radial wave : ℝ}
    (inside : radial ∈ Ioc (0 : ℝ) 1) (waveIn : wave ∈ Icc (-1 : ℝ) 1) :
    let pos := (√radial, wave)
    ContDiffAt ℝ ∞ (radialCoeff data rows) pos ∧ ContDiffAt ℝ ∞ (transverseCoeff data rows) pos ∧
      ContDiffAt ℝ ∞ (axialCoeff data rows) pos ∧ ContDiffAt ℝ ∞ (heightCoeff data rows) pos := by
  have hs := sin_arcsin (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (sqrt_nonneg radial)) (sqrt_le_one.mpr inside.2)
  have positive := normalSq_positive (beta := arcsin (√radial)) data tube (label_mem wave)
  simp only [parameters, hs, sine_label waveIn] at positive
  have radialIn : FoldedMatrixCoefficients.radial (√radial, wave) ∈ Ioc 0 1 := by
    simpa [FoldedMatrixCoefficients.radial, sq_sqrt inside.1.le] using inside
  have angularIn : angular (√radial, wave) ≤ 1 := by
    change wave ^ 2 ≤ 1
    nlinarith [mul_nonneg (sub_nonneg.mpr waveIn.2) (show 0 ≤ 1 + wave by linarith [waveIn.1])]
  exact coefficients_smooth data rows (fun band => (cap band).1) _ radialIn angularIn positive

theorem radius_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) :
    ContDiffOn ℝ ∞ (radius data rows) domain := by
  intro base valid
  let rad := radius data rows base
  let site := (base, rad)
  let residual := fun arg : (ℝ × ℝ) × ℝ => level data rows arg.2 arg.1.2 - arg.1.1
  obtain ⟨inside, value⟩ := radius_facts buffer valid
  have ax := (coeffs_at tube rows cap inside valid.2).2.2.1
  have argSmooth : ContDiffAt ℝ ∞ (fun arg : (ℝ × ℝ) × ℝ => (√arg.2, arg.1.2)) site :=
    (contDiffAt_snd.sqrt inside.1.ne').prodMk (contDiffAt_snd.comp _ contDiffAt_fst)
  have smooth : ContDiffAt ℝ ∞ residual site :=
    ((contDiffAt_const.sub contDiffAt_snd).mul ((ax.comp site argSmooth).pow 2)).sub
      (contDiffAt_fst.comp _ contDiffAt_fst)
  let partialMap := fderiv ℝ residual site ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have along : HasFDerivAt (fun arg => residual (base, arg)) partialMap rad :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have agree : EqOn (fun arg => level data rows arg base.2) (axialSquare (roundSection data rows) (labelOf base.2))
      (Icc (0 : ℝ) 1) := by
    intro arg ha
    simpa only [sine_label valid.2] using level_on_label data rows ha (labelOf base.2)
  have hr : rad ∈ Icc (0 : ℝ) 1 := ⟨inside.1.le, inside.2⟩
  have negative := (derivWithin_congr agree (agree hr)).trans_lt ((buffer.radial _ (label_mem base.2)).2.2.2 rad hr)
  have diff : DifferentiableAt ℝ (fun arg => level data rows arg base.2) rad := by
    simpa only [residual, sub_add_cancel] using along.differentiableAt.add_const base.1
  rw [diff.derivWithin (uniqueDiffOn_Icc_zero_one _ hr)] at negative
  have nz : deriv (fun arg => residual (base, arg)) rad ≠ 0 := by
    change deriv (fun arg => level data rows arg base.2 - base.1) rad ≠ 0
    rw [deriv_sub_const]
    exact negative.ne
  have inv : partialMap.IsInvertible := ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv nz).unique along⟩
  have translate (pos : ℝ × ℝ) (hp : pos ∈ domain) :
      radius data rows pos = source data rows (√pos.1) (labelOf pos.2) := by
    rw [source, sq_sqrt hp.1.1, ← radius_on_label, sine_label hp.2]
  have scont := (source_smooth tube rows cap buffer ((sq_sqrt valid.1.1).trans_lt valid.1.2)
    (labelOf base.2)).continuousAt
  have pc : Continuous (fun arg : ℝ × ℝ => (√arg.1, labelOf arg.2)) := by unfold labelOf; fun_prop
  have continuous : ContinuousWithinAt (radius data rows) domain base :=
    ((scont.comp (f := fun arg : ℝ × ℝ => (√arg.1, labelOf arg.2)) pc.continuousAt).continuousWithinAt).congr
      translate (translate base valid)
  have graph := (continuousWithinAt_id.prodMk continuous).tendsto
  apply (smooth.contDiffAt_implicitFunction (by simp) inv).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ valid
  filter_upwards [graph.eventually (smooth.eventually_apply_eq_iff_implicitFunction (by simp) inv),
    self_mem_nhdsWithin] with pos unique hp
  apply (unique.mp _).symm
  change level data rows (radius data rows pos) pos.2 - pos.1 = level data rows rad base.2 - base.1
  rw [(radius_facts buffer hp).2, value, sub_self, sub_self]

end Cartan.DoubledRayInvariantRadius
