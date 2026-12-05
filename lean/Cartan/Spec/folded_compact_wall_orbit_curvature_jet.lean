import Cartan.Defs
import Cartan.Lib.FoldedCompactCurvatureJets

namespace Cartan.Spec

/-- The orbit curvature belonging to the gap that vanishes at the focal wall has uniformly bounded values and first coordinate derivatives up to that wall on each bounded window of fine centers. -/
def folded_compact_wall_orbit_curvature_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ radius : ℝ, 0 < radius → ∃ bound : ℝ, 0 ≤ bound ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ site ∈ Cartan.FoldedFrozenJetWindow.window radius, Cartan.FoldedCompactCurvatureJets.FirstJetBoundAt (Cartan.FoldedCompactCurvatureJets.curvature param (Cartan.Folded.roundSection moving rows) (2 : Fin 3).succ) site bound)

end Cartan.Spec
