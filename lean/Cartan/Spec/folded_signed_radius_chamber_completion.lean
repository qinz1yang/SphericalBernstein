import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- An odd height continuous on the signed chamber with Lipschitz estimates on all open positive radius rectangles has a locally Lipschitz profile on the plane. It agrees at every positive radius on the entire closed label interval. -/
def folded_signed_radius_chamber_completion : Prop :=
  ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.prod (Set.univ : Set ℝ) Cartan.SharpContinuation.labels) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ upper : ℝ, 0 < upper → ∃ constant : NNReal, LipschitzOnWith constant (fun site : ℝ × ℝ => height (Real.log site.1) site.2) (Set.prod (Set.Ioo (0 : ℝ) upper) (Set.Ioo (0 : ℝ) (Real.pi / 6)))) → ∃ profile : ℝ × ℝ → ℝ, LocallyLipschitz profile ∧ ∀ logq label, label ∈ Cartan.SharpContinuation.labels → profile (Real.exp logq, label) = height logq label

end Cartan.Spec
