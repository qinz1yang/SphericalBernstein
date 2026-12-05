import Cartan.Defs
import Cartan.Lib.FoldedCompactCurvatureJets

namespace Cartan.Spec

/-- The two orbit curvatures whose central gaps stay positive on the closed half chamber have uniformly bounded first jets on each bounded log-radius window of fine centers. -/
def folded_compact_regular_orbit_curvature_jets : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ radius : ℝ, 0 < radius → ∃ bound : ℝ, 0 ≤ bound ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ site ∈ Cartan.FoldedFrozenJetWindow.window radius, ∀ index : Fin 3, index ≠ 2 → Cartan.FoldedCompactCurvatureJets.FirstJetBoundAt (Cartan.FoldedCompactCurvatureJets.curvature param (Cartan.Folded.roundSection moving rows) index.succ) site bound)

end Cartan.Spec
