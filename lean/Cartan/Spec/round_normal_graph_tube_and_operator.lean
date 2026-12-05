import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- Every closed, smooth, two-sided embedded hypersurface of positive dimension in the round sphere has smooth normal tube coordinates, and each small smooth height gives a graph ambiently diffeomorphic to the center. Its mean curvature is affine in the height Hessian with positive definite principal coefficient and has the spherical Jacobi operator as its derivative at the center. -/
def round_normal_graph_tube_and_operator : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (surface : Set (Cartan.Sphere (n + 1))) (normal : Cartan.Round.Space (n + 2) → Cartan.Round.Space (n + 2)), Cartan.Round.ClosedSurface n surface → Cartan.Round.UnitNormal n (Cartan.Round.inSpace surface) normal → ∃ radius : ℝ, 0 < radius ∧ Cartan.Round.TubeCoordinates surface normal radius ∧ Cartan.Round.AmbientGraph surface normal radius ∧ ∀ point (patch : Cartan.Round.Patch n (n + 2)), patch.At (Cartan.Round.inSpace surface) point → Cartan.Round.EllipticGraphAt patch.chart (normal ∘ patch.chart) patch.base radius ∧ ∀ speed : Cartan.Round.Space n → ℝ, ContDiffAt ℝ Cartan.Round.smoothOrder speed patch.base → HasDerivAt (fun time : ℝ => Cartan.Round.graphTrace patch.chart (normal ∘ patch.chart) (fun base => time * speed base) patch.base) (Cartan.Round.jacobi patch.chart patch.base (normal point) speed) 0

end Cartan.Spec
