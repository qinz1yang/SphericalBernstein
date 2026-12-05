import Cartan.Lib.FoldedBracketingDensity
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.FoldedContactJetIntegration

noncomputable section

open Set MeasureTheory

namespace Cartan.FoldedGatedProductEnergy

open Folded SharpContinuation FoldedContactTestIntegral FoldedContactJetIntegration

def energy (points : Field (Vec 3)) (param : ℝ) (field : Field ℝ) (site : ℝ × ℝ) :=
  weight points param site * (field site.1 site.2 ^ 2 + ‖slope points param field site‖ ^ 2)

theorem gated_integrable {sectionMap : Field (Vec 4)} {param : ℝ} (positive : 0 < param) (small : param ≤ 1)
    (geometry : FoldedBracketingCoefficients.Bounds param sectionMap) {field : Field ℝ}
    (smoothField : ChamberSmooth field) (gate : ClosedJet param sectionMap field) :
    Integrable (energy (sectionSlice sectionMap) param field) CylinderTestJets.stripMeasure := by
  let den := FoldedBracketingDensity.density param sectionMap field
  let mass := MovingWindowForms.radialMass param
  have eqn (site : ℝ × ℝ) : energy (sectionSlice sectionMap) param field site = mass site.1 * den site.1 site.2 := by
    rw [energy, norm_slope]
    dsimp only [weight, mass, den, FoldedBracketingDensity.density]
    ring
  have cont : ContinuousOn (energy (sectionSlice sectionMap) param field) strip := by
    rw [show energy (sectionSlice sectionMap) param field = _ from funext eqn]
    exact fun site hs => (((CylinderTailWeight.mass_continuous positive.le).continuousAt.comp continuousAt_fst).mul
      (FoldedBracketingDensity.density_cont positive geometry smoothField hs.2)).continuousWithinAt
  have measurable : AEStronglyMeasurable (energy (sectionSlice sectionMap) param field) CylinderTestJets.stripMeasure := by
    rw [CylinderTestJets.stripMeasure_eq]
    exact cont.aestronglyMeasurable (isOpen_univ.prod isOpen_Ioo).measurableSet
  have massInt := FoldedBracketingRadial.mass_integrable positive small
  have finite : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (Real.pi / 6))) :=
    ⟨by simp [Measure.restrict_apply_univ, measure_Ioo_lt_top]⟩
  apply ((massInt.mul_const 3000).comp_fst (volume.restrict (Ioo (0 : ℝ) (Real.pi / 6)))).mono' measurable
  filter_upwards [CylinderTestJets.ae_mem_strip] with site hs
  obtain ⟨lo, hi, _⟩ := FoldedBracketingDensity.density_bounds geometry gate site.1 hs.2
  have nonnegative := CylinderTailWeight.mass_nonneg positive.le site.1
  rw [eqn, Real.norm_of_nonneg (mul_nonneg nonnegative lo)]
  exact mul_le_mul_of_nonneg_left hi nonnegative

theorem test_integrable {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param)
    (regular : FoldedChamberHessianFiber.Regular points) (test : chamberTests) :
    Integrable (energy points param (testField test)) CylinderTestJets.stripMeasure := by
  have eqn : energy points param (testField test) = FoldedContactShiftEnergy.energyJet points param test :=
    funext fun site => (energy_jet_norm points param test site).symm
  rw [eqn]
  exact FoldedContactShiftEnergy.energy_integrable hp regular test

theorem integral_eq {sectionMap : Field (Vec 4)} {param : ℝ} {field : Field ℝ}
    (finite : Integrable (energy (sectionSlice sectionMap) param field) CylinderTestJets.stripMeasure) :
    ∫ site, energy (sectionSlice sectionMap) param field site ∂CylinderTestJets.stripMeasure = energySq param sectionMap field := by
  rw [← chamber_eq finite]
  unfold chamber energySq
  apply integral_congr_ae
  filter_upwards [] with time
  apply intervalIntegral.integral_congr
  intro label _
  simp only [energy, norm_slope, weight, MovingWindowForms.radialMass, FoldedChamberHessianFiber.massRatio]
  ring

end Cartan.FoldedGatedProductEnergy
