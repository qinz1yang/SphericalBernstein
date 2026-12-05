import Cartan.Spec.folded_gate_mixed_volume_bound
import Cartan.Lib.FoldedGateEnergyDensity
import Cartan.Lib.FoldedChamberCauchy

noncomputable section

open MeasureTheory Set

namespace Cartan.Proof

open Folded SharpContinuation FoldedEnergyTesting FoldedGateEnergyDensity FoldedContactTestIntegral

private theorem scaled_volume_fiber {base ratio rate speed test speedSlope testSlope : ℝ}
    (ratioPos : 0 ≤ ratio) (rateBound : |rate| ≤ ratio / 65536)
    (speedPos : 0 ≤ speedSlope) (testPos : 0 ≤ testSlope) :
    (65536 * (base * rate * speed * test)) ^ 2 ≤
      (base * ratio * (speed ^ 2 + speedSlope)) * (base * ratio * (test ^ 2 + testSlope)) := by
  have scaled : |65536 * rate| ≤ ratio := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65536)]
    linarith only [rateBound]
  have rateSq : (65536 * rate) ^ 2 ≤ ratio ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ratioPos).2 scaled
  have values := mul_le_mul (le_add_of_nonneg_right speedPos : speed ^ 2 ≤ _)
    (le_add_of_nonneg_right testPos : test ^ 2 ≤ _) (sq_nonneg test) (add_nonneg (sq_nonneg _) speedPos)
  calc
    _ = base ^ 2 * (65536 * rate) ^ 2 * (speed ^ 2 * test ^ 2) := by ring
    _ ≤ base ^ 2 * ratio ^ 2 * ((speed ^ 2 + speedSlope) * (test ^ 2 + testSlope)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left rateSq (sq_nonneg _)) values
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

theorem folded_gate_mixed_volume_bound : Cartan.Spec.folded_gate_mixed_volume_bound := by
  intro moving dim dimension
  dsimp only
  intro tube cylinder
  obtain ⟨cutoff, cutoffPos, bounds⟩ := FoldedBracketingCoefficients.fine dimension tube cylinder
  obtain ⟨positive, small⟩ := FoldedBracketingCoefficients.parameters dimension
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready
  let param := parameter dim
  let sectionMap := roundSection moving rows
  have geometry := bounds rows force ready
  intro smallVolume axis unit height speed _ heightJet speedSmooth speedJet test unitTest
  let points := sectionSlice sectionMap
  let slice (site : ℝ × ℝ) := measureSlice points param site.1 site.2
  let base (site : ℝ × ℝ) := MovingWindowForms.radialMass param site.1 * (3 * Real.cos (3 * site.2)) * (slice site).jac
  let rate (site : ℝ × ℝ) := deriv (fun amp => volumeError param sectionMap force axis ![site.1, site.2, amp, 0, 0, 0])
    (height site.1 site.2)
  let mixed (site : ℝ × ℝ) := base site * rate site * speed site.1 site.2 * testField test site.1 site.2
  change |chamber mixed| ≤ (1 / 65536) * energyNorm param sectionMap speed
  have energyForm (field : Field ℝ) (site : ℝ × ℝ) : energyDensity param sectionMap field site =
      base site * √(1 + (slice site).speed ^ 2) * (field site.1 site.2 ^ 2 + slopeSq param sectionMap field site.1 site.2) := by
    rw [energyDensity_weight]
    dsimp only [FoldedContactJetIntegration.weight, FoldedChamberHessianFiber.massRatio, base, slice, points]
    ring
  have speedInt := closed_integrable positive small geometry speedSmooth speedJet
  have testInt := test_integrable positive geometry test
  have nonneg (field : Field ℝ) : ∀ᵐ site ∂CylinderTestJets.stripMeasure, 0 ≤ energyDensity param sectionMap field site :=
    CylinderTestJets.ae_mem_strip.mono fun _ inside => nonnegative positive geometry field inside
  have pointwise : ∀ᵐ site ∂CylinderTestJets.stripMeasure, (65536 * mixed site) ^ 2 ≤
      energyDensity param sectionMap speed site * energyDensity param sectionMap (testField test) site := by
    filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
    have labelClosed : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
    have bound := smallVolume axis unit site.1 site.2 inside.2 (height site.1 site.2) (heightJet.1 _ _ labelClosed)
    rw [energyForm, energyForm]
    exact scaled_volume_fiber (Real.sqrt_nonneg _) bound (FoldedBracketingDensity.slope_nonnegative _ _)
      (FoldedBracketingDensity.slope_nonnegative _ _)
  have estimate := FoldedChamberCauchy.chamber_sq_le speedInt testInt (nonneg speed) (nonneg _) pointwise
  have scaled : chamber (fun site => 65536 * mixed site) = 65536 * chamber mixed := by
    simp only [chamber, intervalIntegral.integral_const_mul, integral_const_mul]
  rw [scaled, chamber_energyDensity, chamber_energyDensity] at estimate
  have speedPos : 0 ≤ energySq param sectionMap speed := by
    rw [← chamber_energyDensity, chamber_eq speedInt]
    exact integral_nonneg_of_ae (nonneg speed)
  have testBound : energySq param sectionMap (testField test) ≤ 1 := by
    simpa using (Real.sqrt_le_iff.mp unitTest).2
  have normSq : energyNorm param sectionMap speed ^ 2 = energySq param sectionMap speed := Real.sq_sqrt speedPos
  have square : (65536 * chamber mixed) ^ 2 ≤ energyNorm param sectionMap speed ^ 2 := by
    rw [normSq]
    exact estimate.trans (mul_le_of_le_one_right speedPos testBound)
  have absolute := abs_le_of_sq_le_sq square (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65536)] at absolute
  linarith only [absolute]

end Cartan.Proof
