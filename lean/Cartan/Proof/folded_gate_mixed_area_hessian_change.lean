import Cartan.Spec.folded_gate_mixed_area_hessian_change
import Cartan.Lib.FoldedMixedAreaRepresentation
import Cartan.Lib.FoldedGatedProductEnergy

noncomputable section

open Set Filter MeasureTheory

namespace Cartan.Proof

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral FoldedContactJetIntegration
open FoldedEnergyTesting FoldedGateJacobiTesting FoldedMixedFiberDifferential FoldedMixedChamberJets
open FoldedMixedAreaRepresentation FoldedGatedProductEnergy

private theorem product_of_scaled_bound {bound size value : ℝ} (hb : 0 < bound) (hs : 0 ≤ size)
    (estimate : ∀ scale : ℝ, 0 ≤ scale → 2 * scale * |value| ≤ bound * (size ^ 2 + scale ^ 2)) :
    |value| ≤ bound * size := by
  let scale := |value| / bound
  have hn : 0 ≤ scale := div_nonneg (abs_nonneg _) hb.le
  have cancel : scale * bound = |value| := div_mul_cancel₀ _ hb.ne'
  have boundSq : bound * (scale ^ 2 + scale ^ 2) ≤ bound * (size ^ 2 + scale ^ 2) := calc
    _ = 2 * scale * |value| := by rw [← cancel]; ring
    _ ≤ _ := estimate scale hn
  have le : scale ≤ size := (sq_le_sq₀ hn hs).mp (by linarith only [le_of_mul_le_mul_left boundSq hb])
  rw [← cancel, mul_comm bound size]
  exact mul_le_mul_of_nonneg_right le hb.le

private theorem at_prepared_center {sectionMap : Field (Vec 4)} {param : ℝ} (hp : 0 < param) (small : param ≤ 1)
    (geometry : FoldedBracketingCoefficients.Bounds param sectionMap)
    (box : ∀ time label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → (dataAt (sectionSlice sectionMap) param time label).WithinBudget)
    {height speed : Field ℝ} (hs : ChamberSmooth height) (hg : ClosedJet param sectionMap height)
    (ds : ChamberSmooth speed) (dg : ClosedJet param sectionMap speed) (test : chamberTests) (unit : UnitTest param sectionMap test) :
    |areaPairing param sectionMap height speed test - centerPairing param sectionMap speed test| ≤ budget * energyNorm param sectionMap speed := by
  let points := sectionSlice sectionMap
  let change := fun site => kernel points param height speed test site - kernel points param 0 speed test site
  let speedEnergy := energy points param speed
  let testEnergy := energy points param (testField test)
  have ir : Integrable speedEnergy CylinderTestJets.stripMeasure := gated_integrable hp small geometry ds dg
  have it : Integrable testEnergy CylinderTestJets.stripMeasure := test_integrable hp.le geometry.regular test
  have smoothZero : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have gateZero : ClosedJet param sectionMap (0 : Field ℝ) := by
    constructor
    · intro time label _; norm_num
    · intro time label _; simp [slopeSq, derivAxis]
  obtain ⟨ie, endpoint⟩ := representation hp geometry.regular box hs ds hg dg test
  obtain ⟨ic, center⟩ := representation hp geometry.regular box smoothZero ds gateZero dg test
  have centerEq : centerPairing param sectionMap speed test = ∫ site, kernel points param 0 speed test site ∂CylinderTestJets.stripMeasure := by
    simpa only [areaPairing, zero_add, centerPairing] using center
  have result : (∫ site, change site ∂CylinderTestJets.stripMeasure) =
      areaPairing param sectionMap height speed test - centerPairing param sectionMap speed test := by
    rw [endpoint, centerEq, ← integral_sub ie ic]
  have unitSq : energySq param sectionMap (testField test) ≤ 1 := by
    simpa only [one_pow] using (Real.sqrt_le_iff.mp unit).2
  have speedSq : energySq param sectionMap speed ≤ energyNorm param sectionMap speed ^ 2 :=
    (Real.sqrt_le_iff.mp (le_refl (energyNorm param sectionMap speed))).2
  apply product_of_scaled_bound (by norm_num) (Real.sqrt_nonneg _)
  intro scale nonnegative
  have pointwise : ∀ᵐ site ∂CylinderTestJets.stripMeasure, ‖2 * scale * change site‖ ≤
      budget * (speedEnergy site + scale ^ 2 * testEnergy site) := by
    filter_upwards [CylinderTestJets.ae_mem_strip] with site hi
    let fiber := dataAt points param site.1 site.2
    let base := fieldJet points param height site
    let vel := fieldJet points param speed site
    let dir := fieldJet points param (testField test) site
    have hval : |base.1| ≤ 1 / 2 ^ 23 := hg.1 _ _ ⟨by linarith [hi.2.1,Real.pi_pos],hi.2.2.le⟩
    have hcov : ‖base.2‖ ≤ 1 / 120000 := by
      change ‖FoldedContactJetIntegration.slope (sectionSlice sectionMap) param height site‖ ≤ _
      rw [← Real.sqrt_sq (norm_nonneg _), norm_slope]
      exact hg.2 _ _ hi.2
    let cross := mixed (coeff fiber, base) vel dir - mixed (coeff fiber, 0) vel dir
    have eqn : 2 * scale * change site = weight points param site * (2 * scale * cross) := by
      dsimp only [change, kernel, cross, base, dir, vel, siteCoeff, fiber]
      rw [zero_jet]
      ring
    have hw := weight_nonneg hp.le geometry.regular hi
    rw [Real.norm_eq_abs, eqn, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ weight points param site * (budget * (jetSq vel + scale ^ 2 * jetSq dir)) :=
        mul_le_mul_of_nonneg_left (polar_bound fiber (box _ _ hi.2) base vel dir hval hcov scale) hw
      _ = _ := by dsimp only [speedEnergy, testEnergy, vel, dir, fieldJet, jetSq, energy]; ring
  have integrated := norm_integral_le_of_norm_le
    (f := fun site => 2 * scale * change site) (g := fun site => budget * (speedEnergy site + scale ^ 2 * testEnergy site))
    ((ir.add (it.const_mul (scale ^ 2))).const_mul budget) pointwise
  rw [Real.norm_eq_abs, integral_const_mul, result, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) nonnegative),
    integral_const_mul, integral_add ir (it.const_mul _), integral_const_mul, integral_eq ir, integral_eq it] at integrated
  apply integrated.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have right := mul_le_mul_of_nonneg_left unitSq (sq_nonneg scale)
  exact add_le_add speedSq (by simpa only [mul_one] using right)

theorem folded_gate_mixed_area_hessian_change : Cartan.Spec.folded_gate_mixed_area_hessian_change := by
  intro moving dim dimension
  dsimp only
  intro tube cylinder
  have params := FoldedBracketingCoefficients.parameters dimension
  have fine := (FoldedBracketingCoefficients.fine dimension tube cylinder).and
    (FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 (by norm_num))
  obtain ⟨cutoff, positive, prepared⟩ := fine
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready _ height speed hs hg ds dg _ test unit
  obtain ⟨geometry, _, _, _, box⟩ := prepared rows force ready
  exact at_prepared_center params.1 params.2 geometry box hs hg ds dg test unit

end Cartan.Proof
