import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- A classical C² solution of the scalar round minimal graph equation in stereographic Euclidean coordinates is smooth on its open domain in dimension greater than two. -/
def round_stereographic_minimal_graph_smooth : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (domain : Set (Cartan.Vec dim)) (graph : Cartan.Vec dim → ℝ), IsOpen domain → ContDiffOn ℝ 2 graph domain → (∀ point ∈ domain, let slope := gradient graph point; let hessian := fderiv ℝ (fderiv ℝ graph) point; (∑ index : Fin dim, hessian (Cartan.Round.axis index) (Cartan.Round.axis index)) - hessian slope slope / (1 + ‖slope‖ ^ 2) = 2 * (dim : ℝ) * (inner ℝ point slope - graph point) / (1 + ‖point‖ ^ 2 + (graph point) ^ 2)) → ContDiffOn ℝ Cartan.Round.smoothOrder graph domain

end Cartan.Spec
