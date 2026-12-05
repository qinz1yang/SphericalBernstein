import Cartan.Defs
import Cartan.Lib.BindingSpeedEstimates

namespace Cartan.Spec

/-- In a scalar product identity, a positive common weight in the numerator estimates, coefficient lower bound and coefficient derivative estimate cancels. This gives a uniform value bound on closed labels and a uniform center slope bound on the open chamber. -/
def folded_binding_weighted_product_jet : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.BindingSpeedEstimates.SlopeComparison param sectionMap → ∀ weight : ℝ → ℝ, (∀ logq, 0 ≤ logq → 0 < weight logq) → ∀ numerator coefficient angular : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth angular → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → numerator logq label = angular logq label * coefficient logq label) → Cartan.BindingSpeedEstimates.ScaledValue weight numerator → Cartan.BindingSpeedEstimates.ScaledDifferential weight numerator → Cartan.BindingSpeedEstimates.LowerPairing weight coefficient → Cartan.BindingSpeedEstimates.ScaledDifferential weight coefficient → ∃ bound : ℝ, Cartan.FoldedGateSpeedTransfer.JetBoundOn param sectionMap angular (Set.Ici (0 : ℝ)) bound

end Cartan.Spec
