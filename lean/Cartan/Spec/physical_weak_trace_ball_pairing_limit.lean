import Cartan.Defs
import Cartan.Lib.PhysicalWeakTraceLimit

namespace Cartan.Spec

/-- Strong L² convergence of the scalar and gradient passes through the bounded elliptic pairing with each fixed compactly supported smooth probe. -/
def physical_weak_trace_ball_pairing_limit : Prop :=
  ∀ (dim : ℕ) (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients dim) (load value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (sequence : ℕ → Cartan.Vec dim → ℝ), (∀ index, ContDiffOn ℝ 1 (sequence index) (Cartan.PhysicalSchauderAtlas.ball dim 3)) → Cartan.PhysicalWeakTraceLimit.WeakPair 2 value derivative → Cartan.PhysicalWeakTraceLimit.ConvergesOnBall 2 sequence value derivative → (∀ probe, Cartan.PhysicalHessianEnergyCore.BallProbe probe → Filter.Tendsto (fun index => coeff.action (sequence index) probe) Filter.atTop (nhds (Cartan.PhysicalHessianEnergyCore.ballLoad load probe))) → Cartan.PhysicalWeakTraceLimit.WeakEquation coeff load value derivative

end Cartan.Spec
