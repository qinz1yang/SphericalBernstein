import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- A nonempty closed embedded round hypersurface has stationary Hausdorff area exactly when its spherical mean curvature vanishes. In a unit normal gauge its first derivative is minus the integrated trace times speed and its stationary second derivative is minus the Jacobi pairing. -/
def round_hypersurface_stationarity_and_jacobi : Prop :=
  Cartan.Round.StationarityCriterion ∧ (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cartan.Round.Space n) M] [IsManifold (modelWithCornersSelf ℝ (Cartan.Round.Space n)) Cartan.Round.smoothOrder M] [T2Space M] [CompactSpace M] [Nonempty M] (embedding : M → Cartan.Sphere (n + 1)), Cartan.Round.Embedding embedding → Cartan.Round.ClosedSurface n (Set.range embedding)) ∧ ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → ∀ normal speed, Cartan.Round.UnitNormal (k + 4) (Cartan.Round.inSpace surface) normal → Cartan.Round.SmoothAlong (k + 4) (Cartan.Round.inSpace surface) speed → HasDerivAt (Cartan.Round.normalArea surface normal speed) (Cartan.Round.firstVariation surface normal speed) 0 ∧ (Cartan.stationary surface → HasDerivAt (deriv (Cartan.Round.normalArea surface normal speed)) (Cartan.Round.jacobiVariation surface normal speed) 0)

end Cartan.Spec
