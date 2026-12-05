import Cartan.Lib.FoldedBracketingDensity
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.FoldedContactJetIntegration

noncomputable section

open MeasureTheory Set

namespace Cartan.FoldedGateEnergyDensity

open Folded SharpContinuation MovingWindowForms FoldedBracketingDensity FoldedContactTestIntegral
open FoldedBracketingCoefficients FoldedContactJetIntegration
open CylinderTestJets (stripMeasure)

def energyDensity (param : ℝ) (sectionMap : Field (Vec 4)) (field : Field ℝ) (site : ℝ × ℝ) :=
  radialMass param site.1 * density param sectionMap field site.1 site.2

theorem energyDensity_weight (param : ℝ) (sectionMap : Field (Vec 4)) (field : Field ℝ) (site : ℝ × ℝ) :
    energyDensity param sectionMap field site = weight (sectionSlice sectionMap) param site *
      (field site.1 site.2 ^ 2 + slopeSq param sectionMap field site.1 site.2) := by
  unfold energyDensity density weight
  ring

theorem chamber_energyDensity (param : ℝ) (sectionMap : Field (Vec 4)) (field : Field ℝ) :
    FoldedContactTestIntegral.chamber (energyDensity param sectionMap field) = energySq param sectionMap field := by
  unfold FoldedContactTestIntegral.chamber
  simp_rw [energyDensity, interval_eq, integral_const_mul]
  exact (energy_eq param sectionMap field).symm

theorem nonnegative {param : ℝ} {sectionMap : Field (Vec 4)} (positive : 0 < param)
    (geometry : Bounds param sectionMap) (field : Field ℝ) {site : ℝ × ℝ} (inside : site ∈ strip) :
    0 ≤ energyDensity param sectionMap field site := by
  rw [energyDensity_weight]
  exact mul_nonneg (weight_nonneg positive.le geometry.regular inside)
    (add_nonneg (sq_nonneg _) (slope_nonnegative _ _))

theorem closed_integrable {param : ℝ} {sectionMap : Field (Vec 4)} {field : Field ℝ}
    (positive : 0 < param) (small : param ≤ 1) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth field) (closed : ClosedJet param sectionMap field) :
    Integrable (energyDensity param sectionMap field) stripMeasure := by
  have major := (FoldedBracketingRadial.mass_integrable positive small).mul_prod
    (integrableOn_const (μ := (volume : Measure ℝ)) (s := Ioo (0 : ℝ) (Real.pi / 6))
      measure_Ioo_lt_top.ne (C := (3000 : ℝ)))
  apply major.mono'
  · change AEStronglyMeasurable _ stripMeasure
    rw [CylinderTestJets.stripMeasure_eq]
    apply ContinuousOn.aestronglyMeasurable _ (MeasurableSet.univ.prod measurableSet_Ioo)
    intro site inside
    exact (((CylinderTailWeight.mass_continuous positive.le).continuousAt.comp continuousAt_fst).mul
      (density_cont positive geometry smooth inside.2)).continuousWithinAt
  · filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
    rw [Real.norm_of_nonneg (nonnegative positive geometry field inside)]
    exact mul_le_mul_of_nonneg_left (density_bounds geometry closed site.1 inside.2).2.1
      (CylinderTailWeight.mass_nonneg positive.le site.1)

theorem test_integrable {param : ℝ} {sectionMap : Field (Vec 4)} (positive : 0 < param)
    (geometry : Bounds param sectionMap) (test : chamberTests) :
    Integrable (energyDensity param sectionMap (testField test)) stripMeasure := by
  have same : energyDensity param sectionMap (testField test) =
      FoldedContactShiftEnergy.energyJet (sectionSlice sectionMap) param test := by
    funext site
    rw [energyDensity_weight, energy_jet_norm, norm_slope]
    rfl
  rw [same]
  exact FoldedContactShiftEnergy.energy_integrable positive.le geometry.regular test

end Cartan.FoldedGateEnergyDensity
