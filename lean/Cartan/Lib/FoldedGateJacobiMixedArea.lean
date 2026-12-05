import Cartan.Lib.FoldedGateJacobiAreaTesting
import Cartan.Lib.FoldedGateJacobiMixedVolume

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedGateJacobiMixedArea

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactJetIntegration FoldedContactTestIntegral
open FoldedGateJacobiJets FoldedGateJacobiFiber FoldedGateJacobiAreaState FoldedGateJacobiAreaTesting
open FoldedEnergyTesting FoldedGateJacobiTesting

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height speed : Field ℝ}

def StretchPositive (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) :=
  ∀ site ∈ strip, ∀ index, 0 < Real.cos (height site.1 site.2) -
    (measureSlice (sectionSlice sectionMap) param site.1 site.2).curv index * Real.sin (height site.1 site.2)

theorem mixed_integrable (hp : 0 < param) (regular : Regular (sectionSlice sectionMap)) (smooth : ChamberSmooth height)
    (speedSmooth : ChamberSmooth speed) (test : chamberTests) (positive : StretchPositive param sectionMap height) :
    Integrable (mixedTerm param sectionMap height speed test) CylinderTestJets.stripMeasure := by
  apply integrable_of_test test
  · intro site inside
    let points := sectionSlice sectionMap
    let coeff := coefficients points param
    let base := state points param height
    have good : regularAt (coeff site) (base site) := (positive site inside 0).ne'
    have atCoeff : ContinuousAt (fun arg => (coeff arg, base arg)) site :=
      (coefficients_cont hp.le regular inside).prodMk (state_cont hp.le regular smooth inside)
    have atHessian := (hessian_smooth good).continuousAt.comp (f := fun arg : Site => (coeff arg, base arg)) atCoeff
    have testSmooth : ChamberSmooth (testField test) := (CylinderChamberDensity.test_properties test).1.contDiffOn
    exact ((weight_cont hp.le regular inside).mul ((atHessian.clm_apply (state_cont hp.le regular speedSmooth inside)).clm_apply
      (state_cont hp.le regular testSmooth inside))).continuousWithinAt
  · intro site outside
    simp [mixedTerm, state_zero test outside]

theorem pairing_eq (hp : 0 < param) (regular : Regular (sectionSlice sectionMap)) (smooth : ChamberSmooth height)
    (speedSmooth : ChamberSmooth speed) (test : chamberTests) (positive : StretchPositive param sectionMap height) :
    areaPairing param sectionMap height speed test = ∫ site, mixedTerm param sectionMap height speed test site ∂CylinderTestJets.stripMeasure := by
  let term := mixedTerm param sectionMap height speed test
  have facts := CylinderChamberDensity.test_properties test
  have finite := mixed_integrable hp regular smooth speedSmooth test positive
  have whole := chamber_eq finite
  rw [CylinderTestJets.stripMeasure_eq] at finite
  have localInt : IntegrableOn term (tsupport test.val) := IntegrableOn.mono_set finite facts.2.2
  rw [← whole, chamber_support test localInt (field := term) (fun _ _ => rfl) (by
    intro site _ outside; simp [term, mixedTerm, state_zero test outside])]
  exact (mixed_formula hp regular smooth speedSmooth test positive).deriv

theorem state_of_zero (points : Field (Vec 3)) (param : ℝ) (site : Site) :
    state points param (0 : Field ℝ) site = 0 := by
  ext index; fin_cases index <;> simp [state, pack, FoldedContactJetIntegration.slope, normalizedSlope, derivAxis]

theorem mixed_bound (hp : 0 < param) (regular : Regular (sectionSlice sectionMap))
    (budget : ∀ site ∈ strip, (dataAt (sectionSlice sectionMap) param site.1 site.2).WithinBudget)
    (smooth : ChamberSmooth height) (jet : ClosedJet param sectionMap height) (speedSmooth : ChamberSmooth speed)
    (finite : MemLp (weightedJet param sectionMap speed) 2 CylinderTestJets.stripMeasure) (test : chamberTests) :
    |areaPairing param sectionMap height speed test - centerPairing param sectionMap speed test| ≤
      (790 / 2 ^ 23 + 350 / 120000) * energyNorm param sectionMap speed * energyNorm param sectionMap (testField test) := by
  let points := sectionSlice sectionMap
  let loss : ℝ := 790 / 2 ^ 23 + 350 / 120000
  let zero := (0 : Field ℝ)
  have heightBound (site : Site) (inside : site ∈ strip) : |height site.1 site.2| ≤ 1 / 2 ^ 23 :=
    jet.1 _ _ ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  have positive : StretchPositive param sectionMap height := fun site inside index =>
    stretches_of_budget (budget site inside) (heightBound site inside) index
  have zeroPositive : StretchPositive param sectionMap zero := by intro site _ index; simp [zero]
  have zeroSmooth : ChamberSmooth zero := contDiffOn_const
  have centerEq : centerPairing param sectionMap speed test = areaPairing param sectionMap zero speed test := by
    simp [centerPairing, areaPairing, zero]
  rw [centerEq, pairing_eq hp regular smooth speedSmooth test positive, pairing_eq hp regular zeroSmooth speedSmooth test zeroPositive,
    ← integral_sub (mixed_integrable hp regular smooth speedSmooth test positive) (mixed_integrable hp regular zeroSmooth speedSmooth test zeroPositive)]
  let left := weightedJet param sectionMap speed
  let right := weightedJet param sectionMap (testField test)
  have testFinite := test_memLp hp.le regular test
  have majorant : Integrable (fun site => loss * (‖left site‖ * ‖right site‖)) CylinderTestJets.stripMeasure :=
    (finite.norm.integrable_mul testFinite.norm).const_mul _
  have bound : ∀ᵐ site ∂CylinderTestJets.stripMeasure, ‖mixedTerm param sectionMap height speed test site -
      mixedTerm param sectionMap zero speed test site‖ ≤ loss * (‖left site‖ * ‖right site‖) := by
    filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
    let base := state points param height site
    let ray := state points param speed site
    let probe := state points param (testField test) site
    let mass := weight points param site
    have nonneg : 0 ≤ mass := weight_nonneg hp.le regular inside
    have cov : ‖tail base‖ ≤ 1 / 120000 := by
      rw [show tail base = slope points param height site from tail_pack ..,
        ← Real.sqrt_sq (norm_nonneg _), norm_slope]
      exact jet.2 _ _ inside.2
    have localBound := mixed_change (budget site inside) (base := base) (heightBound site inside) cov ray probe
    have scaledNorm (direction : Field ℝ) : ‖weightedJet param sectionMap direction site‖ = √mass * ‖state points param direction site‖ := by
      rw [weightedJet, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rfl
    rw [Real.norm_eq_abs, mixedTerm, mixedTerm, state_of_zero, ← mul_sub, abs_mul, abs_of_nonneg nonneg]
    change mass * |change _ base ray probe| ≤ loss * (‖weightedJet _ _ _ site‖ * ‖weightedJet _ _ _ site‖)
    rw [scaledNorm, scaledNorm]
    calc
      _ ≤ mass * (loss * ‖ray‖ * ‖probe‖) := mul_le_mul_of_nonneg_left localBound nonneg
      _ = _ := by
        change mass * (loss * ‖ray‖ * ‖probe‖) = loss * (√mass * ‖ray‖ * (√mass * ‖probe‖))
        linear_combination (loss * ‖ray‖ * ‖probe‖) * (Real.sq_sqrt nonneg).symm
  have estimate := norm_integral_le_of_norm_le majorant bound
  rw [Real.norm_eq_abs, integral_const_mul] at estimate
  apply estimate.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [loss])
  have norm_eq {field : Field ℝ} (member : MemLp (weightedJet param sectionMap field) 2 CylinderTestJets.stripMeasure) :
      ‖member.toLp _‖ = energyNorm param sectionMap field := by
    rw [energyNorm, ← jet_norm_sq hp.le regular member, Real.sqrt_sq (norm_nonneg _)]
  rw [← norm_eq finite, ← norm_eq testFinite]
  exact FoldedGateJacobiMixedVolume.norms_product_bound finite testFinite

end Cartan.FoldedGateJacobiMixedArea
