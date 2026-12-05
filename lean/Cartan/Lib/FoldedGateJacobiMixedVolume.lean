import Cartan.Lib.FoldedGateJacobiJets
import Cartan.Lib.FoldedGateJacobiBrackets

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedGateJacobiMixedVolume

open Folded SharpContinuation FoldedEnergyTesting FoldedGateJacobiTesting FoldedContactTestIntegral
open FoldedContactJetIntegration FoldedGateJacobiBrackets FoldedGateJacobiJets

theorem chamber_bound {field majorant : Site → ℝ} (finite : Integrable majorant CylinderTestJets.stripMeasure)
    (bound : ∀ site ∈ strip, |field site| ≤ majorant site) :
    |chamber field| ≤ ∫ site, majorant site ∂CylinderTestJets.stripMeasure := by
  rw [CylinderTestJets.stripMeasure, integral_prod _ finite, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le finite.integral_prod_left
  filter_upwards [finite.prod_right_ae] with time hint
  rw [FoldedBracketingDensity.interval_eq]
  apply norm_integral_le_of_norm_le hint
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with label inside
  exact bound (time, label) ⟨trivial, inside⟩

theorem norms_product_bound {left right : Site → Vec 3} (hl : MemLp left 2 CylinderTestJets.stripMeasure)
    (hr : MemLp right 2 CylinderTestJets.stripMeasure) :
    (∫ site, ‖left site‖ * ‖right site‖ ∂CylinderTestJets.stripMeasure) ≤ ‖hl.toLp left‖ * ‖hr.toLp right‖ := by
  let first := hl.norm.toLp _
  let second := hr.norm.toLp _
  have eqn : inner ℝ first second = ∫ site, ‖left site‖ * ‖right site‖ ∂CylinderTestJets.stripMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hl.norm.coeFn_toLp, hr.norm.coeFn_toLp] with site hleft hright
    change inner ℝ (hl.norm.toLp _ site) (hr.norm.toLp _ site) = _
    rw [hleft, hright, Real.inner_apply, mul_comm]
  rw [← eqn]
  apply (real_inner_le_norm first second).trans_eq
  simp only [first, second, Lp.norm_toLp, eLpNorm_norm _ hl.aestronglyMeasurable, eLpNorm_norm _ hr.aestronglyMeasurable]

variable {dim : ℕ} {sectionMap : Field (Vec 4)} {force : Vec (dim + 6) → ℝ} {height speed : Field ℝ}

def volumeTerm (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) (axis : Vec dim)
    (height speed : Field ℝ) (test : chamberTests) (site : Site) : ℝ :=
  let param := parameter dim
  let sl := measureSlice (sectionSlice sectionMap) param site.1 site.2
  let rate := deriv (fun amp => volumeError param sectionMap force axis ![site.1, site.2, amp, 0, 0, 0]) (height site.1 site.2)
  timeWeight param site.1 / timeRate param site.1 * (3 * Real.cos (3 * site.2)) * sl.jac * rate * speed site.1 site.2 * test.val site

theorem term_factorization (hp : 0 ≤ parameter dim) (regular : FoldedChamberHessianFiber.Regular (sectionSlice sectionMap))
    (axis : Vec dim) (test : chamberTests) {site : Site} (inside : site ∈ strip) :
    volumeTerm sectionMap force axis height speed test site = volumeMultiplier sectionMap force axis height site *
      (weightedJet (parameter dim) sectionMap speed site 0) * (weightedJet (parameter dim) sectionMap (testField test) site 0) := by
  let mass := weight (sectionSlice sectionMap) (parameter dim) site
  have hw : 0 ≤ mass := weight_nonneg hp regular inside
  let rate := volumeMultiplier sectionMap force axis height site
  have ratio : √(1 + (measureSlice (sectionSlice sectionMap) (parameter dim) site.1 site.2).speed ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  change _ = rate * (√mass * speed site.1 site.2) * (√mass * test.val site)
  calc
    _ = rate * mass * speed site.1 site.2 * test.val site := by
      dsimp only [rate, mass, volumeTerm, volumeMultiplier, weight, MovingWindowForms.radialMass, FoldedChamberHessianFiber.massRatio]
      field_simp [ratio]
    _ = _ := by
      conv_lhs => rw [← Real.mul_self_sqrt hw]
      ring

theorem mixed_bound (hp : 0 ≤ parameter dim) (regular : FoldedChamberHessianFiber.Regular (sectionSlice sectionMap))
    (small : SmallVolumeDerivative dim sectionMap force) {axis : Vec dim} (unit : ‖axis‖ = 1)
    (jet : ClosedJet (parameter dim) sectionMap height)
    (finite : MemLp (weightedJet (parameter dim) sectionMap speed) 2 CylinderTestJets.stripMeasure) (test : chamberTests) :
    |volumePairing dim sectionMap force axis height speed test| ≤
      (1 / 65536) * energyNorm (parameter dim) sectionMap speed * energyNorm (parameter dim) sectionMap (testField test) := by
  let left := weightedJet (parameter dim) sectionMap speed
  let right := weightedJet (parameter dim) sectionMap (testField test)
  have testFinite := test_memLp hp regular test
  let major := fun site => (1 / 65536) * (‖left site‖ * ‖right site‖)
  have hi : Integrable major CylinderTestJets.stripMeasure := (finite.norm.integrable_mul testFinite.norm).const_mul _
  have pointwise (site : Site) (inside : site ∈ strip) : |volumeTerm sectionMap force axis height speed test site| ≤ major site := by
    rw [term_factorization hp regular axis test inside, abs_mul, abs_mul, mul_assoc]
    apply mul_le_mul (abs_volumeMultiplier small unit jet inside) _ (by positivity) (by norm_num)
    exact mul_le_mul (PiLp.norm_apply_le (left site) 0) (PiLp.norm_apply_le (right site) 0) (abs_nonneg _) (norm_nonneg _)
  change |chamber (volumeTerm sectionMap force axis height speed test)| ≤ _
  apply (chamber_bound hi pointwise).trans
  dsimp only [major]
  rw [integral_const_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have norm_eq {field : Field ℝ} (member : MemLp (weightedJet (parameter dim) sectionMap field) 2 CylinderTestJets.stripMeasure) :
      ‖member.toLp _‖ = energyNorm (parameter dim) sectionMap field := by
    rw [energyNorm, ← jet_norm_sq hp regular member, Real.sqrt_sq (norm_nonneg _)]
  rw [← norm_eq finite, ← norm_eq testFinite]
  exact norms_product_bound finite testFinite

end Cartan.FoldedGateJacobiMixedVolume
