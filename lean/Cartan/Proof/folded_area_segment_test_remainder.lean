import Cartan.Spec.folded_area_segment_test_remainder
import Cartan.Lib.FoldedSegmentMixedArea

noncomputable section

open Set

namespace Cartan.Proof

open Folded SharpContinuation FoldedEnergyTesting FoldedGateJacobiTesting FoldedSegmentMixedArea

private theorem segment_rate_remainder {path rate : ℝ → ℝ} {loss : ℝ}
    (rateAt : ∀ scale ∈ Icc (0 : ℝ) 1, HasDerivAt path (rate scale) scale)
    (bound : ∀ scale ∈ Icc (0 : ℝ) 1, |rate scale - rate 0| ≤ scale * loss) :
    |path 1 - path 0 - rate 0| ≤ loss / 2 := by
  let remainder (scale : ℝ) := path scale - path 0 - scale * rate 0
  have derivative (scale : ℝ) (inside : scale ∈ Icc (0 : ℝ) 1) :
      HasDerivAt remainder (rate scale - rate 0) scale :=
    ((rateAt scale inside).sub_const (path 0)).sub (hasDerivAt_mul_const (rate 0))
  have quadratic (scale : ℝ) : HasDerivAt (fun arg : ℝ => arg * arg * (loss / 2)) (scale * loss) scale := by
    convert (((hasDerivAt_id' scale).mul (hasDerivAt_id' scale)).mul_const (loss / 2)) using 1
    ring
  have result := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun scale inside => (derivative scale inside).continuousAt.continuousWithinAt)
    (fun scale inside => (derivative scale (Ico_subset_Icc_self inside)).hasDerivWithinAt)
    (by simp [remainder]) quadratic
    (fun scale inside => (Real.norm_eq_abs _).symm ▸ bound scale (Ico_subset_Icc_self inside))
    (right_mem_Icc.mpr zero_le_one)
  simpa [remainder, Real.norm_eq_abs] using result

set_option maxHeartbeats 1600000 in
theorem folded_area_segment_test_remainder : Cartan.Spec.folded_area_segment_test_remainder := by
  intro moving dim dimension
  dsimp only
  intro tube cylinder
  have params := FoldedBracketingCoefficients.parameters dimension
  have fine := (FoldedBracketingCoefficients.fine dimension tube cylinder).and
    (FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 (by norm_num))
  obtain ⟨cutoff, positive, prepared⟩ := fine
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready _ height smooth jet _ test unit
  obtain ⟨geometry, _, _, _, box⟩ := prepared rows force ready
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let path (scale : ℝ) := firstVariation param sectionMap (scale • height) test
  let rate (scale : ℝ) := areaPairing param sectionMap (scale • height) height test
  have center : rate 0 = centerPairing param sectionMap height test := by simp [rate, areaPairing, centerPairing]
  have budget : ∀ site ∈ FoldedContactTestIntegral.strip,
      (FoldedChamberHessianFiber.dataAt (sectionSlice sectionMap) param site.1 site.2).WithinBudget :=
    fun site inside => box site.1 site.2 inside.2
  have rateAt (scale : ℝ) (segment : scale ∈ Icc (0 : ℝ) 1) : HasDerivAt path (rate scale) scale := by
    have scaled : ChamberSmooth (scale • height) := contDiffOn_const.mul smooth
    have atShift : HasDerivAt (fun amp : ℝ => firstVariation param sectionMap (scale • height + amp • height) test)
        (rate scale) (scale - scale) := by
      rw [sub_self]
      exact (FoldedGateJacobiAreaTesting.mixed_formula (sectionMap := sectionMap) (param := param)
        (height := scale • height) (speed := height) params.1 geometry.regular scaled smooth test
        (scaled_stretch (sectionMap := sectionMap) (param := param) (height := height) budget jet segment)).differentiableAt.hasDerivAt
    have combine (arg : ℝ) : scale • height + (arg - scale) • height = arg • height := by
      rw [← add_smul, show scale + (arg - scale) = arg by ring]
    simpa only [path, combine] using atShift.comp_sub_const scale scale
  have finite := FoldedGateJacobiJets.closed_memLp (param := param) (sectionMap := sectionMap)
    (field := height) params.1 params.2 geometry smooth jet
  have bound (scale : ℝ) (segment : scale ∈ Icc (0 : ℝ) 1) :
      |rate scale - rate 0| ≤ scale * (fiberBudget * energyNorm param sectionMap height) := by
    rw [center]
    have nonneg : 0 ≤ scale * fiberBudget * energyNorm param sectionMap height :=
      mul_nonneg (mul_nonneg segment.1 (by norm_num [fiberBudget])) (Real.sqrt_nonneg _)
    simpa only [mul_one, mul_assoc] using
      (scaled_pairing_bound (sectionMap := sectionMap) (param := param) (height := height) (speed := height)
        params.1 geometry.regular budget smooth jet smooth finite test segment).trans
        (mul_le_mul_of_nonneg_left unit nonneg)
  have finish := segment_rate_remainder rateAt bound
  rw [center] at finish
  simp only [path, one_smul, zero_smul] at finish
  apply finish.trans
  calc
    _ = (fiberBudget / 2) * energyNorm param sectionMap height := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [fiberBudget]) (Real.sqrt_nonneg _)

end Cartan.Proof
