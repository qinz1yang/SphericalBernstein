import Cartan.Defs
import Cartan.Lib.FoldedCompactCurvatureJets

namespace Cartan.Spec

/-- On a bounded log-radius window the meridian curvature of every sufficiently fine center is differentiable on regular rays, with a common bound for its value and coordinate derivatives. -/
def folded_compact_meridian_curvature_first_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ radius : ℝ, 0 < radius → ∃ bound : ℝ, 0 ≤ bound ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ site ∈ Cartan.FoldedFrozenJetWindow.window radius, Cartan.FoldedCompactCurvatureJets.FirstJetBoundAt (Cartan.FoldedCompactCurvatureJets.curvature param (Cartan.Folded.roundSection moving rows) 0) site bound)

end Cartan.Spec
