import Cartan.Defs
import Cartan.Lib.FoldedGateJacobiTesting
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- At a fixed inverse-radius site, a physical residual with zero value and zero amplitude derivative identifies the derivative of the weighted trace with the time-weighted height derivative of the sampled volume error times the speed. -/
def folded_sampled_weighted_trace_rate : Prop :=
  ∀ (dim : ℕ) (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder force → ∀ (time : ℝ) (axis : Cartan.Vec dim) (height speed : Cartan.Field ℝ), let param := Cartan.SharpContinuation.parameter dim; let path := fun amp : ℝ => height + amp • speed; (∀ beta label, Cartan.interior beta label → Cartan.FoldedGateJacobiTesting.traceResidual dim sectionMap force time axis beta label height = 0 ∧ HasDerivAt (fun amp : ℝ => Cartan.FoldedGateJacobiTesting.traceResidual dim sectionMap force time axis beta label (path amp)) 0 0) → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let error := fun angle : ℝ => Cartan.Folded.volumeError param sectionMap force axis ![logq, label, angle, 0, 0, 0]; HasDerivAt (fun amp : ℝ => Cartan.FoldedContactNormalVariation.parallelWeight param sectionMap logq label (path amp logq label) * Cartan.FoldedContactNormalVariation.graphTrace dim sectionMap (path amp) logq label) ((1 - time) * (deriv error (height logq label) * speed logq label)) 0

end Cartan.Spec
