import Cartan.Defs
import Cartan.Lib.WeakTraceBallDirichlet

namespace Cartan.Spec

/-- For any solution in the same Dirichlet class, the sum of the two L² errors is bounded by the test residual bound divided by the coercivity constant. -/
def weak_trace_replacement_energy_error : Prop :=
  ∀ (dim : ℕ), 0 < dim → ∀ domain : Set (Cartan.Vec dim), IsOpen domain → Bornology.IsBounded domain → ∀ (datum : Cartan.WeakTraceBallApproximation.SmoothData dim) (constant error : ℝ), 0 < constant → 0 ≤ error → Cartan.WeakTraceBallDirichlet.CoerciveOnTests domain datum constant → ∀ (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (replacement : Cartan.Vec dim → ℝ) (replacementGrad : Cartan.Vec dim → Cartan.Vec dim), MeasureTheory.MemLp value 2 (MeasureTheory.volume.restrict domain) → MeasureTheory.MemLp derivative 2 (MeasureTheory.volume.restrict domain) → DeGiorgi.HasWeakGrad derivative value domain → Cartan.WeakTraceBallApproximation.WeakSolutionOn domain datum replacement replacementGrad → DeGiorgi.MemH01 (replacement - value) domain → (∀ probe : Cartan.Vec dim → ℝ, DeGiorgi.IsSmoothTestOn domain probe → |Cartan.WeakTraceBallDirichlet.residual domain datum.principal datum.potential datum.load value derivative probe| ≤ error * Cartan.WeakTraceBallDirichlet.pairNorm domain probe (gradient probe)) → Cartan.WeakTraceBallDirichlet.pairNorm domain (replacement - value) (replacementGrad - derivative) ≤ error / constant

end Cartan.Spec
