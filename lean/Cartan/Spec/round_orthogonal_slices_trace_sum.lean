import Cartan.Defs
import Cartan.Lib.CylinderLiftSlicePatches

namespace Cartan.Spec

/-- Two orthogonal immersed slices in an embedded patch whose dimensions add up to its dimension span its tangent space. For a vector perpendicular to both slices, the patch trace is the sum of the two slice traces. -/
def round_orthogonal_slices_trace_sum : Prop :=
  ∀ (leftDim rightDim amb : ℕ) (surface : Set (Cartan.Round.Space amb)) (point : Cartan.Round.Space amb) (left : Cartan.Round.Patch leftDim amb) (right : Cartan.Round.Patch rightDim amb) (target : Cartan.Round.Patch (leftDim + rightDim) amb), Cartan.Round.OrthogonalSlicesAt left right surface point → Cartan.Round.Patch.At target surface point → ∀ (vector : Cartan.Round.Space amb), Cartan.Round.Patch.PerpColumns left vector → Cartan.Round.Patch.PerpColumns right vector → Cartan.Round.Patch.PerpColumns target vector ∧ Cartan.Round.mean target.chart target.base vector = Cartan.Round.mean left.chart left.base vector + Cartan.Round.mean right.chart right.base vector

end Cartan.Spec
