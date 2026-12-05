import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- If an integrand is jointly smooth in the integration variable s and a parameter in ℝ × ℝ^aux, then its integral over s ∈ [0,1] is a smooth function of the parameter. -/
def cartan_unit_interval_parametric_smooth : Prop :=
  ∀ (aux : ℕ) (integrand : ℝ → ℝ × Cartan.Round.Space aux → ℝ), ContDiff ℝ Cartan.Round.smoothOrder (fun point : ℝ × (ℝ × Cartan.Round.Space aux) => integrand point.1 point.2) → ContDiff ℝ Cartan.Round.smoothOrder (fun parameter : ℝ × Cartan.Round.Space aux => ∫ s in (0 : ℝ)..1, integrand s parameter)

end Cartan.Spec
