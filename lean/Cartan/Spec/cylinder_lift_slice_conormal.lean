import Cartan.Defs
import Cartan.Lib.CylinderLiftSlicePatches

namespace Cartan.Spec

/-- The product gradient is tangent to the cylinder and perpendicular to the quotient patch. Its lifted conormal is nonzero and perpendicular to the lifted position and to both slice derivatives. -/
def cylinder_lift_slice_conormal : Prop :=
  ∀ (dim fiberDim : ℕ) (domain : Set (Cartan.Round.Space 7)) (equation : Cartan.Round.Space 7 → ℝ), IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder equation domain → ∀ point ∈ Cartan.Cylinder.levels domain equation, Cartan.Cylinder.productGradient equation point ≠ 0 → ∀ (patch : Cartan.Round.Patch 5 7), Cartan.Round.Patch.At patch (Cartan.Cylinder.levels domain equation) point → ∀ (direction : Cartan.Round.Space dim) (fiber : Cartan.Round.Patch fiberDim dim), ‖direction‖ = 1 → Cartan.Round.Patch.At fiber {vector | ‖vector‖ = 1} direction → let grad := Cartan.Cylinder.productGradient equation point; let lifted := Cartan.Cylinder.liftConormal point direction grad; inner ℝ (Cartan.Round.horizontal point) (Cartan.Round.horizontal grad) = 0 ∧ Cartan.Round.Patch.PerpColumns patch grad ∧ lifted ≠ 0 ∧ inner ℝ (Cartan.Cylinder.location (Cartan.Round.axial point) (Cartan.Round.horizontal point) direction) lifted = 0 ∧ Cartan.Round.Patch.PerpColumns (Cartan.Cylinder.orbitLiftSlice point fiber) lifted ∧ Cartan.Round.Patch.PerpColumns (Cartan.Cylinder.horizontalLiftSlice patch direction) lifted

end Cartan.Spec
