import Cartan.Lib.PhysicalSlopeAreaTesting
import Cartan.Lib.SchauderSupportedJetDerivative

noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff

namespace Cartan.SlopeBallTestRates

open PhysicalSlopeCharts PhysicalSlopeAreaTesting SchauderSupportedJetDerivative DivergenceJets

variable {dim amb : ℕ} {param field : Vec dim → Vec amb} {test graph : Vec dim → ℝ}

theorem pairing_eq_rates (time : ℝ) (densityReg : ContDiffOn ℝ 2 (density param field) (jetStrip dim))
    (graphReg : ContDiffOn ℝ 2 graph (ball 0 4)) (short : ∀ point ∈ ball 0 4, |graph point| < 1 / 1024)
    (testReg : ContDiff ℝ 2 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ ball 0 3) :
    chartPairing param field time graph test = (∫ point in tsupport test, rate (density param field) graph test point) -
      (1 - time) * ∫ point in tsupport test, rate (density param field) 0 test point := by
  let areaDensity := density param field
  let zero : Vec dim → ℝ := 0
  have inFour : tsupport test ⊆ ball 0 4 := inside.trans (ball_subset_ball (by norm_num))
  have zeroBound (point : Vec dim) : |zero point| < 1 / 1024 := by norm_num [zero]
  have ig := (compact_line_derivative isOpen_ball compact inFour graphReg testReg
    (fun point hp => short point (inFour hp)) densityReg).2
  have iz := (compact_line_derivative isOpen_ball compact inFour (graph := zero) contDiffOn_const testReg
    (fun point _ => zeroBound point) densityReg).2
  unfold chartPairing
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet inside (fun point hp => by
    simp [gradient, image_eq_zero_of_notMem_tsupport hp.2, fderiv_of_notMem_tsupport (𝕜 := ℝ) hp.2]),
    ← integral_const_mul, ← integral_sub ig (iz.const_mul (1 - time))]
  apply setIntegral_congr_fun compact.measurableSet
  intro point hp
  have stripOpen : IsOpen (jetStrip dim) :=
    (isOpen_ball.preimage continuous_fst).inter (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)
  have regular {trace : Vec dim → ℝ} (bounded : |trace point| < 1 / 1024) :
      DifferentiableAt ℝ areaDensity (firstJet trace point) :=
    (densityReg.contDiffAt (stripOpen.mem_nhds ⟨inFour hp, bounded⟩)).differentiableAt (by decide)
  change inner ℝ (flux param field time (firstJet graph point)) (gradient test point) +
    source param field time (firstJet graph point) * test point =
      rate areaDensity graph test point - (1 - time) * rate areaDensity zero test point
  rw [rate_eq_partials (regular (short point (inFour hp))), rate_eq_partials (regular (zeroBound point)),
    real_inner_comm, inner_gradient_left]
  have zeroGrad : gradient zero point = 0 := by simp [zero, gradient]
  simp only [source, flux, firstJet, map_sub, map_smul, smul_eq_mul, zeroGrad]
  dsimp [areaDensity, zero]
  ring

end Cartan.SlopeBallTestRates
