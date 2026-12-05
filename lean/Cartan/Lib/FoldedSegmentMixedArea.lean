import Cartan.Lib.FoldedGateJacobiMixedArea

noncomputable section

open Set MeasureTheory

namespace Cartan.FoldedSegmentMixedArea

open Folded SharpContinuation FoldedEnergyTesting FoldedChamberHessianFiber FoldedContactJetIntegration
open FoldedContactTestIntegral FoldedGateJacobiTesting FoldedGateJacobiJets FoldedGateJacobiFiber
open FoldedGateJacobiAreaState FoldedGateJacobiAreaTesting FoldedGateJacobiMixedArea

abbrev fiberBudget : ℝ := 790 / 2 ^ 23 + 350 / 120000

private theorem scaled_size {scale value : ℝ} (segment : scale ∈ Icc (0 : ℝ) 1)
    (size : |value| ≤ 1 / 2 ^ 23) : |scale * value| ≤ 1 / 2 ^ 23 := by
  rw [abs_mul, abs_of_nonneg segment.1]
  exact (mul_le_mul_of_nonneg_right segment.2 (abs_nonneg value)).trans (by simpa using size)

theorem scaled_mixed_change {fiber : Fiber} (budget : fiber.WithinBudget) {base : Vec 3}
    (size : |base 0| ≤ 1 / 2 ^ 23) (slopeBound : ‖tail base‖ ≤ 1 / 120000)
    {scale : ℝ} (segment : scale ∈ Icc (0 : ℝ) 1) (left right : Vec 3) :
    |change fiber (scale • base) left right| ≤ scale * fiberBudget * ‖left‖ * ‖right‖ := by
  have good : regularAt (params fiber) (scale • base) :=
    (stretches_of_budget budget (scaled_size segment size) 0).ne'
  have origin : regularAt (params fiber) 0 := by simp [regularAt, params]
  have tailScale : tail (scale • base) = scale • tail base := by
    ext index; fin_cases index <;> rfl
  have tailZero : tail (0 : Vec 3) = 0 := by ext index; fin_cases index <;> rfl
  apply mixed_of_diagonal
  · intro first second
    change hessian _ (scale • base) _ _ - hessian _ 0 _ _ = _
    rw [hessian_symm good first second, hessian_symm origin first second]; rfl
  · intro direction
    change |hessian _ (scale • base) direction direction - hessian _ 0 direction direction| ≤ _
    rw [diagonal good, diagonal origin, tailScale, tailZero, ← norm_sq_parts direction]
    exact FoldedHessianScaledFiber.scaled_fiber fiber budget (base 0) size (tail base) slopeBound
      scale segment (direction 0) (tail direction)

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height speed : Field ℝ}

theorem scaled_stretch (budget : ∀ site ∈ strip, (dataAt (sectionSlice sectionMap) param site.1 site.2).WithinBudget)
    (jet : ClosedJet param sectionMap height) {scale : ℝ} (segment : scale ∈ Icc (0 : ℝ) 1) :
    StretchPositive param sectionMap (scale • height) := by
  intro site inside index
  exact stretches_of_budget (budget site inside) (scaled_size segment
    (jet.1 _ _ ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩)) index

theorem scaled_pairing_bound (positive : 0 < param) (regular : Regular (sectionSlice sectionMap))
    (budget : ∀ site ∈ strip, (dataAt (sectionSlice sectionMap) param site.1 site.2).WithinBudget)
    (smooth : ChamberSmooth height) (jet : ClosedJet param sectionMap height) (speedSmooth : ChamberSmooth speed)
    (finite : MemLp (weightedJet param sectionMap speed) 2 CylinderTestJets.stripMeasure) (test : chamberTests)
    {scale : ℝ} (segment : scale ∈ Icc (0 : ℝ) 1) :
    |areaPairing param sectionMap (scale • height) speed test - centerPairing param sectionMap speed test| ≤
      scale * fiberBudget * energyNorm param sectionMap speed * energyNorm param sectionMap (testField test) := by
  let points := sectionSlice sectionMap
  let left := weightedJet param sectionMap speed
  let right := weightedJet param sectionMap (testField test)
  have origin : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have originStretch : StretchPositive param sectionMap 0 := by intro site _ index; simp
  have scaled : ChamberSmooth (scale • height) := contDiffOn_const.mul smooth
  have stretch := scaled_stretch budget jet segment
  have center : centerPairing param sectionMap speed test = areaPairing param sectionMap 0 speed test := by
    simp [centerPairing, areaPairing]
  rw [center, pairing_eq positive regular scaled speedSmooth test stretch,
    pairing_eq positive regular origin speedSmooth test originStretch, ← integral_sub
      (mixed_integrable positive regular scaled speedSmooth test stretch)
      (mixed_integrable positive regular origin speedSmooth test originStretch)]
  have testFinite := test_memLp positive.le regular test
  have majorant : Integrable (fun site => (scale * fiberBudget) * (‖left site‖ * ‖right site‖))
      CylinderTestJets.stripMeasure := (finite.norm.integrable_mul testFinite.norm).const_mul _
  have estimate := norm_integral_le_of_norm_le majorant (f := fun site =>
    mixedTerm param sectionMap (scale • height) speed test site - mixedTerm param sectionMap 0 speed test site) (by
      filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
      let base := state points param height site
      let ray := state points param speed site
      let probe := state points param (testField test) site
      let mass := weight points param site
      have nonneg : 0 ≤ mass := weight_nonneg positive.le regular inside
      have size : |base 0| ≤ 1 / 2 ^ 23 := jet.1 _ _ ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
      have cov : ‖tail base‖ ≤ 1 / 120000 := by
        rw [show tail base = slope points param height site from tail_pack ..,
          ← Real.sqrt_sq (norm_nonneg _), norm_slope]
        exact jet.2 _ _ inside.2
      have localBound := scaled_mixed_change (budget site inside) size cov segment ray probe
      have scaledState : state points param (scale • height) site = scale • base := by
        simpa only [zero_add, state_of_zero] using state_affine positive.le regular origin smooth scale inside
      have normJet (field : Field ℝ) : ‖weightedJet param sectionMap field site‖ = √mass * ‖state points param field site‖ := by
        rw [weightedJet, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        rfl
      rw [Real.norm_eq_abs, mixedTerm, mixedTerm, scaledState, state_of_zero, ← mul_sub, abs_mul, abs_of_nonneg nonneg]
      change mass * |change _ (scale • base) ray probe| ≤ scale * fiberBudget *
        (‖weightedJet _ _ _ site‖ * ‖weightedJet _ _ _ site‖)
      rw [normJet, normJet]
      calc
        _ ≤ mass * (scale * fiberBudget * ‖ray‖ * ‖probe‖) := mul_le_mul_of_nonneg_left localBound nonneg
        _ = _ := by
          change mass * (scale * fiberBudget * ‖ray‖ * ‖probe‖) =
            scale * fiberBudget * (√mass * ‖ray‖ * (√mass * ‖probe‖))
          linear_combination (scale * fiberBudget * ‖ray‖ * ‖probe‖) * (Real.sq_sqrt nonneg).symm)
  rw [Real.norm_eq_abs, integral_const_mul] at estimate
  apply estimate.trans
  rw [mul_assoc (scale * fiberBudget)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg segment.1 (by norm_num [fiberBudget]))
  have normEq {field : Field ℝ} (member : MemLp (weightedJet param sectionMap field) 2 CylinderTestJets.stripMeasure) :
      ‖member.toLp _‖ = energyNorm param sectionMap field := by
    rw [energyNorm, ← jet_norm_sq positive.le regular member, Real.sqrt_sq (norm_nonneg _)]
  rw [← normEq finite, ← normEq testFinite]
  exact FoldedGateJacobiMixedVolume.norms_product_bound finite testFinite

end Cartan.FoldedSegmentMixedArea
