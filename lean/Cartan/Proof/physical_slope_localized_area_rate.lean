import Cartan.Spec.physical_slope_localized_area_rate
import Cartan.Lib.SlopeBallLocalizedMass
import Cartan.Lib.SlopeBallTestRates

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.Proof

theorem physical_slope_localized_area_rate : Cartan.Spec.physical_slope_localized_area_rate := by
  intro dim center normal tube chart rayReg densityReg time height heightReg short test lift
    testReg compact inside liftReg liftOn liftOff
  have inFour : tsupport test ⊆ ball 0 4 := inside.trans (ball_subset_ball (by norm_num))
  have zeroShort : PhysicalSchauderVariation.inTube dim center 0 := fun _ _ => by norm_num
  have graphReg := heightReg.comp_contDiffOn (chart.paramRegular.of_le (show (2 : ℕ∞ω) ≤ 4 by decide))
  rw [SlopeBallLocalizedMass.areaRate_eq tube chart rayReg densityReg heightReg short testReg compact inFour liftReg liftOn liftOff,
    SlopeBallLocalizedMass.areaRate_eq tube chart rayReg densityReg (height := 0) contDiff_const zeroShort
      testReg compact inFour liftReg liftOn liftOff,
    SlopeBallTestRates.pairing_eq_rates time densityReg graphReg (fun point member => short _ (SlopeBallLocalizedMass.param_mem chart member))
      testReg compact inside]
  rw [mul_sub, mul_left_comm (1 - time)]
  rfl

end Cartan.Proof
