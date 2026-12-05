import Cartan.Spec.axial_meridian_normal_second_form
import Cartan.Lib.RoundPatchLocalRetraction
import Cartan.Lib.ScalarWeightedChartJets
import Cartan.Proof.axial_meridian_normal_second_form.Normal

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.AxialTraceCharts
open Cartan.MeridianNormalPairing Cartan.ScalarWeightedChartJets

theorem axial_meridian_normal_second_form : Cartan.Spec.axial_meridian_normal_second_form := by
  intro dim scale hs hs' surface point source hat normal hn direction hd
  let weight := fun pos => (dilationLength scale (axial (source.chart pos)))⁻¹
  let linear := stretchLinear scale direction
  let lifted := liftNormal scale normal direction
  let target := meridianPatch scale source direction
  have hchart : target.chart = fun pos => weight pos • linear (source.chart pos) := by
    funext pos
    simp only [target, meridianPatch, weight, linear, liftPoint, stretchLinear_apply]
  have hw : ContDiffAt ℝ ∞ weight source.base := weight_smooth hs hs' hat.smoothAt
  have pair (vec : Space 7) : ⟪linear vec, lifted⟫_ℝ = (normalLength scale (axial normal))⁻¹ * ⟪vec, normal⟫_ℝ :=
    stretch_pair hs hd vec normal
  change NormalAt target lifted ∧ secondForm target.chart source.base lifted = _
  constructor
  · refine ⟨unit_lift hs hs' hn.1 hd, ?_, ?_⟩
    · change ⟪target.chart source.base, lifted⟫_ℝ = 0
      rw [hchart, real_inner_smul_left, pair, hn.2.1, mul_zero, mul_zero]
    · intro idx
      change ⟪first target.chart source.base idx, lifted⟫_ℝ = 0
      rw [hchart, first_weighted linear (hw.differentiableAt (by simp)) (hat.smoothAt.differentiableAt (by simp))]
      simp only [inner_add_left, real_inner_smul_left, pair, hn.2.1, hn.2.2, mul_zero, add_zero]
  · ext row col
    change ⟪second target.chart source.base row col, lifted⟫_ℝ =
      (1 / (dilationLength scale (axial point) * normalLength scale (axial normal))) *
        ⟪second source.chart source.base row col, normal⟫_ℝ
    rw [hchart, second_weighted linear hw hat.smoothAt]
    simp only [inner_add_left, real_inner_smul_left, pair, hn.2.1, hn.2.2, mul_zero, add_zero]
    simp only [weight, hat.1, one_div, mul_inv_rev]
    ring

end Cartan.Proof
