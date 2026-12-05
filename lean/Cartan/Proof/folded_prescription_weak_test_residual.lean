import Cartan.Spec.folded_prescription_weak_test_residual
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.folded_prescribed_trace_volume_balance
import Cartan.Proof.folded_volume_error_height_segment
import Cartan.Lib.FoldedGateGlobalTraceOrientation
import Cartan.Lib.FoldedGateEnergyDensity
import Cartan.Lib.FoldedChamberCauchy

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedEnergyTesting FoldedCenterPreparation
open FoldedContactNormalVariation FoldedContactTestIntegral FoldedContactEulerTesting
open FoldedGateEnergyDensity FoldedGateTracePairingReduction
open CylinderTestJets (stripMeasure)

namespace FoldedPrescriptionWeakTesting

private def testedEuler (param : ℝ) (sectionMap : Field (Vec 4)) (field : Field ℝ)
    (test : chamberTests) (site : Site) : ℝ :=
  3 * (test.val site * euler (lagrangian (sectionSlice sectionMap) param) field site)

private theorem integral_formula {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {field : Field ℝ} (smooth : ChamberSmooth field)
    (small : ∀ site ∈ strip, |field site.1 site.2| ≤ 1 / 2^23) (test : chamberTests) :
    let sectionMap := roundSection moving rows
    let density := testedEuler param sectionMap field test
    Integrable density stripMeasure ∧ firstVariation param sectionMap field test = ∫ site, density site ∂stripMeasure := by
  intro sectionMap density
  have facts := CylinderChamberDensity.test_properties test
  have smoothAt (site : Site) (inside : site ∈ strip) := smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)
  have lagAt (site : Site) (inside : site ∈ strip) := FoldedGateMixedEuler.lagrangian_regular positive tube regular buffer
    smooth inside ((small site inside).trans (by norm_num))
  have finite : Integrable density stripMeasure := by
    apply integrable_of_test test
    · intro site inside
      exact (continuousAt_const.mul (facts.1.continuous.continuousAt.mul
        (euler_continuousAt (smoothAt site inside) (lagAt site inside)))).continuousWithinAt
    · intro site outside
      simp [density, testedEuler, image_eq_zero_of_notMem_tsupport outside]
  exact ⟨finite, (firstVariation_euler test (fun site member => smoothAt site (facts.2.2 member))
    (fun site member => lagAt site (facts.2.2 member))).trans (chamber_eq finite)⟩

private theorem residual_square {base speed error height test heightSlope testSlope : ℝ}
    (speedPos : 0 ≤ speed) (bound : |error| ≤ speed / 65536 * |height|)
    (heightPos : 0 ≤ heightSlope) (testPos : 0 ≤ testSlope) :
    (65536 * (base * error * test)) ^ 2 ≤
      (base * speed * (height ^ 2 + heightSlope)) * (base * speed * (test ^ 2 + testSlope)) := by
  have scaled : |65536 * error| ≤ speed * |height| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65536)]
    linarith only [bound]
  have square : (65536 * error)^2 ≤ speed^2 * height^2 := by
    simpa only [mul_pow, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg speedPos (abs_nonneg _))).2 scaled
  have product := mul_le_mul (le_add_of_nonneg_right heightPos : height ^ 2 ≤ _)
    (le_add_of_nonneg_right testPos : test ^ 2 ≤ _) (sq_nonneg test) (add_nonneg (sq_nonneg _) heightPos)
  calc
    _ = base ^ 2 * ((65536 * error) ^ 2 * test ^ 2) := by ring
    _ ≤ base ^ 2 * ((speed ^ 2 * height ^ 2) * test ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right square (sq_nonneg _)) (sq_nonneg _)
    _ = (base ^ 2 * speed ^ 2) * (height ^ 2 * test ^ 2) := by ring
    _ ≤ (base ^ 2 * speed ^ 2) * ((height ^ 2 + heightSlope) * (test ^ 2 + testSlope)) :=
      mul_le_mul_of_nonneg_left product (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

end FoldedPrescriptionWeakTesting

open FoldedPrescriptionWeakTesting

set_option maxHeartbeats 1800000 in
theorem folded_prescription_weak_test_residual : Cartan.Spec.folded_prescription_weak_test_residual := by
  intro moving dim dimension param tube cylinder
  obtain ⟨initial, initialPos, prepare⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  have buffers : FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows)) := by
    refine ⟨initial, initialPos, ?_⟩
    intro rows force ready
    exact prepare rows (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  obtain ⟨cutoff, cutoffPos, atCenter⟩ := buffers.and (FoldedBracketingCoefficients.fine dimension tube cylinder)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap derivative time timeRange map height solution gate test unitTest
  obtain ⟨positive, paramBound⟩ := FoldedBracketingCoefficients.parameters dimension
  obtain ⟨buffer, geometry⟩ := atCenter rows force ready
  obtain ⟨bands, _, _, _, forceSmooth, _, _, errorAt⟩ := ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(bands band).1, (bands band).2.1⟩
  have regular := fun band => (caps band).1
  obtain ⟨orientation, signUnit, calibration⟩ := FoldedGateGlobalTraceOrientation.exists_orientation moving dim dimension
    tube rows caps buffer geometry.regular
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unitAxis : ‖axis‖ = 1 := by simp [axis, Round.axis]
  have heightSmall (site : Site) (inside : site ∈ strip) : |height site.1 site.2| ≤ 1 / 2^23 :=
    gate.1 _ _ ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  have zeroSmall (site : Site) (_ : site ∈ strip) : |(0 : Field ℝ) site.1 site.2| ≤ 1 / 2^23 := by norm_num
  have zeroSmooth : ChamberSmooth (0 : Field ℝ) := contDiff_const.contDiffOn
  let load := fun field => testedEuler param sectionMap field test
  let residual := fun site => load height site - (1 - time) * load 0 site
  obtain ⟨heightFinite, heightEq⟩ := integral_formula positive tube regular buffer solution.smoothHeight heightSmall test
  obtain ⟨zeroFinite, zeroEq⟩ := integral_formula positive tube regular buffer zeroSmooth zeroSmall test
  have tested : (∫ site, residual site ∂stripMeasure) = firstVariation param sectionMap height test -
      (1 - time) * firstVariation param sectionMap 0 test := by
    rw [heightEq, zeroEq, integral_sub heightFinite (zeroFinite.const_mul (1 - time)), integral_const_mul]
  let points := sectionSlice sectionMap
  let speed := fun site : Site => √(1 + (measureSlice points param site.1 site.2).speed ^ 2)
  let base := fun site => 3 * reference points param site
  have energyForm (field : Field ℝ) (site : Site) : energyDensity param sectionMap field site =
      base site * speed site * (field site.1 site.2 ^ 2 + slopeSq param sectionMap field site.1 site.2) := by
    rw [energyDensity_weight]
    dsimp only [base, speed, reference, points, FoldedContactJetIntegration.weight, MovingWindowForms.radialMass,
      FoldedChamberHessianFiber.massRatio]
    ring
  have pointwise : ∀ᵐ site ∂stripMeasure, (65536 * residual site) ^ 2 ≤
      energyDensity param sectionMap height site * energyDensity param sectionMap (testField test) site := by
    filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
    let weight := parallelWeight param sectionMap site.1 site.2
    let physical := fun field => graphTrace dim sectionMap field site.1 site.2
    let error := fun amp : ℝ => volumeError param sectionMap force axis ![site.1, site.2, amp, 0, 0, 0]
    have converted (field : Field ℝ) (smooth : ChamberSmooth field) (small : |field site.1 site.2| ≤ 1 / 2^23) :
        euler (lagrangian points param) field site = -(reference points param site * orientation) *
          (weight (field site.1 site.2) * physical field) := by
      have jets := FoldedGateMixedEuler.lagrangian_regular positive tube regular buffer smooth inside (small.trans (by norm_num))
      have law := calibration field smooth site inside small
      rw [contactTrace_eq (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)) jets] at law
      have eqn := (div_eq_iff (reference_pos positive geometry.regular inside).ne').mp law
      change -euler (lagrangian points param) field site = orientation * (weight (field site.1 site.2) * physical field) *
        reference points param site at eqn
      linear_combination -eqn
    have balance : weight (height site.1 site.2) * physical height = (1 - time) * (error (height site.1 site.2) + weight 0 * physical 0) :=
      folded_prescribed_trace_volume_balance moving dim dimension tube rows buffer force time map height solution axis unitAxis site.1 site.2 inside.2
    let factor := -(orientation * (1 - time))
    have identity : residual site = base site * (factor * error (height site.1 site.2)) * test.val site := by
      change 3 * (test.val site * euler (lagrangian points param) height site) -
        (1 - time) * (3 * (test.val site * euler (lagrangian points param) 0 site)) = _
      rw [converted height solution.smoothHeight (heightSmall site inside), converted 0 zeroSmooth (zeroSmall site inside), balance]
      dsimp only [base, factor, Pi.zero_apply]
      ring
    have errZero : error 0 = 0 := (errorAt axis unitAxis site.1 site.2 0 inside.2 (by norm_num)).1
    have errBound := folded_volume_error_height_segment dim sectionMap force forceSmooth derivative axis unitAxis site.1 site.2 inside.2
      (height site.1 site.2) (heightSmall site inside)
    change |error (height site.1 site.2) - error 0| ≤ speed site / 65536 * |height site.1 site.2| at errBound
    rw [errZero, sub_zero] at errBound
    have factorBound : |factor| ≤ 1 := by
      rw [abs_neg, abs_mul, signUnit, one_mul, abs_of_nonneg (sub_nonneg.mpr timeRange.2)]
      linarith [timeRange.1]
    rw [identity, energyForm, energyForm]
    apply residual_square (Real.sqrt_nonneg _)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) factorBound).trans errBound
    · exact FoldedBracketingDensity.slope_nonnegative _ _
    · exact FoldedBracketingDensity.slope_nonnegative _ _
  have nonneg (field : Field ℝ) : ∀ᵐ site ∂stripMeasure, 0 ≤ energyDensity param sectionMap field site :=
    CylinderTestJets.ae_mem_strip.mono fun _ inside => nonnegative positive geometry field inside
  have finiteHeight := closed_integrable positive paramBound geometry solution.smoothHeight gate
  have finiteTest := test_integrable positive geometry test
  have integralEnergy (field : Field ℝ) (finite : Integrable (energyDensity param sectionMap field) stripMeasure) :
      (∫ site, energyDensity param sectionMap field site ∂stripMeasure) = energySq param sectionMap field :=
    (chamber_eq finite).symm.trans (chamber_energyDensity ..)
  have upper := AngularForcingWeightedCauchyAux.sq_integral_le_of_sq_le_mul finiteHeight finiteTest (nonneg height) (nonneg _) pointwise
  rw [integral_const_mul, tested, integralEnergy height finiteHeight, integralEnergy _ finiteTest] at upper
  have heightNonneg : 0 ≤ energySq param sectionMap height := (integralEnergy height finiteHeight) ▸ integral_nonneg_of_ae (nonneg height)
  have testBound : energySq param sectionMap (testField test) ≤ 1 := by simpa using (Real.sqrt_le_iff.mp unitTest).2
  have square := upper.trans (mul_le_of_le_one_right heightNonneg testBound)
  rw [← Real.sq_sqrt heightNonneg] at square
  have estimate := abs_le_of_sq_le_sq square (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65536)] at estimate
  unfold energyNorm
  linarith only [estimate]

end Cartan.Proof
