import Cartan.Defs
import Cartan.Lib.FoldedBindingTrialFlux

namespace Cartan.Spec

/-- At a single regular label the two raw error budgets transfer a unit signed quadratic drop to a three-quarter drop for either sign of the amplitude. -/
def folded_binding_raw_secant_transfer : Prop :=
  ∀ (reference actual : Cartan.Field (Cartan.Vec 3)) (param time label amp : ℝ), 0 < param → label ∈ Set.Ioo 0 (Real.pi / 6) → let original := Cartan.FoldedBindingTrialFlux.mass reference time label; (Real.pi / 6 - label) / 4096 ≤ original → |Cartan.FoldedBindingTrialFlux.mass actual time label - original| ≤ original / 8 → |Cartan.FoldedBindingTrialFlux.secant actual param time label amp - Cartan.FoldedBindingTrialFlux.secant reference param time label amp| ≤ (1 / 32768) * (Real.pi / 6 - label) → amp * Cartan.FoldedBindingTrialFlux.change reference param time label amp ≤ -(amp ^ 2) → amp * Cartan.FoldedBindingTrialFlux.change actual param time label amp ≤ -(3 / 4) * amp ^ 2

end Cartan.Spec
