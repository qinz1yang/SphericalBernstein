import Cartan.Spec.positive_regular_meridian_area_formula
import Cartan.Lib.MeridianAngularMass
import Cartan.Lib.MeridianAngularJacobian

namespace Cartan.Proof

theorem positive_regular_meridian_area_formula : Cartan.Spec.positive_regular_meridian_area_formula := by
  intro dim allowed
  cases dim with
  | zero => omega
  | succ count =>
    refine ⟨MeridianAngularMass.factor (count + 1), MeridianAngularMass.factor_pos _ (Nat.succ_pos count), ?_⟩
    intro field regular distinct integrable
    apply MeridianAngularMass.area_of_chart_jacobian regular distinct integrable
    exact fun param pos inside valid => MeridianAngularJacobian.chart_jacobian count regular param pos inside valid

end Cartan.Proof
