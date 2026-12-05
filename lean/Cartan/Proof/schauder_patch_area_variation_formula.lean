import Cartan.Spec.schauder_patch_area_variation_formula
import Cartan.Lib.SchauderLocalizedFullArea

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
open SchauderLocalizedFullArea SchauderSupportedJetDerivative DivergenceJets

theorem schauder_patch_area_variation_formula : Cartan.Spec.schauder_patch_area_variation_formula := by
  intro dim center normal tube patch domain densityReg time height heightReg short test extension
    testReg compact inside extReg liftTest
  let graph := height ∘ patch.chart
  let zero : Vec (dim + 4) → ℝ := 0
  let areaDensity := density patch.chart normal
  have zeroShort : inTube dim center 0 := fun _ _ => by norm_num
  rw [fullFirstArea_eq_rate tube patch heightReg short testReg compact inside extReg liftTest densityReg,
    fullFirstArea_eq_rate tube patch (height := 0) contDiff_const zeroShort testReg compact inside extReg liftTest densityReg]
  have incl : domain ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have graphReg : ContDiffOn ℝ 2 graph domain :=
    heightReg.comp_contDiffOn ((patch.regular.mono incl).of_le (by decide))
  have chartShort (point) (hp : point ∈ domain) : |graph point| < 1 / 1024 :=
    short (patch.chart point) (SchauderShortGraphPatchGeometry.chart_mem patch (incl hp))
  have zeroBound (point : Vec (dim + 4)) : |zero point| < 1 / 1024 := by norm_num [zero]
  have ig := (compact_line_derivative Metric.isOpen_ball compact inside graphReg testReg
    (fun point hp => chartShort point (inside hp)) densityReg).2
  have iz := (compact_line_derivative Metric.isOpen_ball compact inside (graph := zero) contDiffOn_const testReg
    (fun point _ => zeroBound point) densityReg).2
  change (∫ point in domain, source patch.chart normal time (firstJet graph point) * test point +
    fderiv ℝ test point (flux patch.chart normal time (firstJet graph point))) =
      (∫ point in tsupport test, rate areaDensity graph test point) -
      (1 - time) * ∫ point in tsupport test, rate areaDensity zero test point
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet inside (fun point hp => by
    simp [image_eq_zero_of_notMem_tsupport hp.2, fderiv_of_notMem_tsupport (𝕜 := ℝ) hp.2]),
    ← integral_const_mul, ← integral_sub ig (iz.const_mul (1 - time))]
  apply setIntegral_congr_fun compact.measurableSet
  intro point hp
  have stripOpen : IsOpen (jetStrip domain) :=
    (Metric.isOpen_ball.preimage continuous_fst).inter (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)
  have regular {field : Vec (dim + 4) → ℝ} (bounded : |field point| < 1 / 1024) :
      DifferentiableAt ℝ areaDensity (firstJet field point) :=
    (densityReg.contDiffAt (stripOpen.mem_nhds ⟨inside hp, bounded⟩)).differentiableAt (by decide)
  change _ = rate areaDensity graph test point - (1 - time) * rate areaDensity zero test point
  rw [rate_eq_partials (regular (chartShort point (inside hp))), rate_eq_partials (regular (zeroBound point))]
  have zeroGrad : gradient zero point = 0 := by simp [zero, gradient]
  simp only [source, flux, firstJet, map_sub, map_smul, smul_eq_mul, zeroGrad]
  dsimp [areaDensity, zero]
  ring

end Cartan.Proof
