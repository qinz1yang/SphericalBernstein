import Cartan.Defs
import Cartan.Lib.WeakTraceBallDirichlet

namespace Cartan.Spec

/-- If the limit residual vanishes on smooth tests, uniform coefficient and load convergence give real bounds tending to zero for the approximating residuals in the dual of the test-pair norm. -/
def weak_trace_replacement_residual_consistency : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)), IsOpen domain → Bornology.IsBounded domain → ∀ (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients dim) (load value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (lower bound : ℝ) (data : ℕ → Cartan.WeakTraceBallApproximation.SmoothData dim), Cartan.WeakTraceBallApproximation.ApproximationOn domain coeff load lower bound data → MeasureTheory.MemLp value 2 (MeasureTheory.volume.restrict domain) → MeasureTheory.MemLp derivative 2 (MeasureTheory.volume.restrict domain) → (∀ probe : Cartan.Vec dim → ℝ, DeGiorgi.IsSmoothTestOn domain probe → Cartan.WeakTraceBallDirichlet.residual domain coeff.principal coeff.potential load value derivative probe = 0) → ∃ error : ℕ → ℝ, (∀ index, 0 ≤ error index) ∧ Filter.Tendsto error Filter.atTop (nhds 0) ∧ ∀ (index : ℕ) (probe : Cartan.Vec dim → ℝ), DeGiorgi.IsSmoothTestOn domain probe → |Cartan.WeakTraceBallDirichlet.residual domain (data index).principal (data index).potential (data index).load value derivative probe| ≤ error index * Cartan.WeakTraceBallDirichlet.pairNorm domain probe (gradient probe)

end Cartan.Spec
