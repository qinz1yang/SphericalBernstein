import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- Fitted coordinate bounds persist with the stated relaxed constants under exact metric germ agreement or the specified small errors, given positivity of the prepared metric. -/
def folded_sharp_cayley_bounds_of_metric_germ_or_error : Prop :=
  ∀ (fitted prepared : Cartan.Coords 6 → Cartan.SqMat 6) (coord : Cartan.Coords 6), Cartan.FoldedSharpDistanceCharts.BoundsAt fitted coord (13 / 10) 12 1536 → ((prepared =ᶠ[nhds coord] fitted) ∨ (|(prepared coord)⁻¹ 2 2 - (fitted coord)⁻¹ 2 2| ≤ 1 / 2000 ∧ |Cartan.FoldedSharpDistanceCharts.heightThirdSq prepared coord - Cartan.FoldedSharpDistanceCharts.heightThirdSq fitted coord| ≤ 1 / 2000 ∧ ∀ weights, |Cartan.quadratic (fitted coord) weights - Cartan.quadratic (prepared coord) weights| ≤ 1 / 2000 * Cartan.quadratic (prepared coord) weights ∧ |Cartan.quadratic (Cartan.FoldedSharpDistanceCharts.heightHessian fitted coord) weights - Cartan.quadratic (Cartan.FoldedSharpDistanceCharts.heightHessian prepared coord) weights| ≤ 1 / 2000 * Cartan.quadratic (prepared coord) weights)) → (prepared coord).PosDef → Cartan.FoldedSharpDistanceCharts.BoundsAt prepared coord (1301 / 1000) (1201 / 100) 1537

end Cartan.Spec
