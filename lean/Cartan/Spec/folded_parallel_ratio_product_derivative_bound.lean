import Cartan.Defs
import Cartan.Lib.FoldedCompactCurvatureJets

namespace Cartan.Spec

/-- A common first-jet bound for four curvature fields bounds each coordinate derivative of the product of their parallel factors by the four-term product rule. -/
def folded_parallel_ratio_product_derivative_bound : Prop :=
  ∀ (curvature : Fin 4 → Cartan.Coords 3 → ℝ) (site : Cartan.Coords 3) (bound : ℝ), 0 ≤ bound → (∀ index, Cartan.FoldedCompactCurvatureJets.FirstJetBoundAt (curvature index) site bound) → ∀ axis : Fin 3, |Cartan.coordinateDeriv (fun arg : Cartan.Coords 3 => ∏ index : Fin 4, (Real.cos (arg 2) - curvature index arg * Real.sin (arg 2))) site axis| ≤ 4 * (1 + bound) ^ 3 * (1 + 2 * bound)

end Cartan.Spec
