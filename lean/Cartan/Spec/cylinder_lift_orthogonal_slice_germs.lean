import Cartan.Defs
import Cartan.Lib.CylinderLiftSlicePatches

namespace Cartan.Spec

/-- The lift lies in the unit sphere. At each quotient patch and unit fiber direction there is a sphere patch whose orbit slice and the fixed-direction lift of the quotient patch are mutually orthogonal immersed germs in the lift. -/
def cylinder_lift_orthogonal_slice_germs : Prop :=
  ∀ (fiberDim : ℕ), Cartan.Cylinder.CoordinateGeometry (fiberDim + 1) → ∀ (domain : Set (Cartan.Round.Space 7)) (equation : Cartan.Round.Space 7 → ℝ), (∀ target ∈ Cartan.Cylinder.liftedLevel (fiberDim + 1) domain equation, ‖target‖ = 1) ∧ ∀ point ∈ Cartan.Cylinder.levels domain equation, ∀ (patch : Cartan.Round.Patch 5 7), Cartan.Round.Patch.At patch (Cartan.Cylinder.levels domain equation) point → ∀ (direction : Cartan.Round.Space (fiberDim + 1)), ‖direction‖ = 1 → ∃ fiber : Cartan.Round.Patch fiberDim (fiberDim + 1), Cartan.Round.Patch.At fiber {vector | ‖vector‖ = 1} direction ∧ Cartan.Round.OrthogonalSlicesAt (Cartan.Cylinder.orbitLiftSlice point fiber) (Cartan.Cylinder.horizontalLiftSlice patch direction) (Cartan.Cylinder.liftedLevel (fiberDim + 1) domain equation) (Cartan.Cylinder.location (Cartan.Round.axial point) (Cartan.Round.horizontal point) direction)

end Cartan.Spec
