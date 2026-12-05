import Cartan.Defs
import Cartan.Lib.FoldedContactJetIntegration

namespace Cartan.Spec

/-- Reflection of an odd height across the central label gives differentiability and the same normalized center covector bound on either open half chamber. -/
def folded_slab_reflected_height_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param : ℝ) (height : Cartan.Field ℝ), let sectionMap := Cartan.Folded.roundSection moving rows; let points := Cartan.Folded.sectionSlice sectionMap; Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ logq label : ℝ, |label| ∈ Set.Ioo 0 (Real.pi / 6) → DifferentiableAt ℝ (Function.uncurry points) (logq, label) → DifferentiableAt ℝ (Function.uncurry height) (logq, label) ∧ ‖Cartan.FoldedContactJetIntegration.slope points param height (logq, label)‖ ≤ 1 / 120000

end Cartan.Spec
