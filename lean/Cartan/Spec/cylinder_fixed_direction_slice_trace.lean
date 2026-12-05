import Cartan.Defs
import Cartan.Lib.CylinderLiftSlicePatches

namespace Cartan.Spec

/-- At fixed fiber direction, tracing the horizontal second form against a lifted quotient conormal gives the quotient trace plus the five-dimensional conformal correction, all multiplied by cosh of the time. -/
def cylinder_fixed_direction_slice_trace : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Round.Space 7)) (equation : Cartan.Round.Space 7 → ℝ), ∀ point ∈ Cartan.Cylinder.levels domain equation, ∀ (patch : Cartan.Round.Patch 5 7), Cartan.Round.Patch.At patch (Cartan.Cylinder.levels domain equation) point → ∀ (direction : Cartan.Round.Space dim), ‖direction‖ = 1 → ∀ (vector : Cartan.Round.Space 7), inner ℝ (Cartan.Round.horizontal point) (Cartan.Round.horizontal vector) = 0 → Cartan.Round.Patch.PerpColumns patch vector → let slice := Cartan.Cylinder.horizontalLiftSlice patch direction; Cartan.Round.mean slice.chart slice.base (Cartan.Cylinder.liftConormal point direction vector) = Real.cosh (Cartan.Round.axial point) * (Cartan.Round.mean patch.chart patch.base vector + 5 * Real.tanh (Cartan.Round.axial point) * Cartan.Round.axial vector)

end Cartan.Spec
