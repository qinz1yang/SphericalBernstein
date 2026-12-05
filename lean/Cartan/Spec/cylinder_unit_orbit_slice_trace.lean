import Cartan.Defs
import Cartan.Lib.CylinderLiftSlicePatches

namespace Cartan.Spec

/-- At fixed quotient point the orbit trace is minus the fiber dimension times sech of the time times the axial component divided by tanh of the time, written using the hyperbolic identity. -/
def cylinder_unit_orbit_slice_trace : Prop :=
  ∀ (dim fiberDim : ℕ) (point : Cartan.Round.Space 7), 0 < Cartan.Round.axial point → ∀ (direction : Cartan.Round.Space dim) (fiber : Cartan.Round.Patch fiberDim dim), Cartan.Round.Patch.At fiber {vector | ‖vector‖ = 1} direction → ∀ (vector : Cartan.Round.Space 7), let slice := Cartan.Cylinder.orbitLiftSlice point fiber; let time := Cartan.Round.axial point; Cartan.Round.mean slice.chart slice.base (Cartan.Cylinder.liftConormal point direction vector) = Real.cosh time * ((fiberDim : ℝ) * (Real.tanh time - (Real.tanh time)⁻¹) * Cartan.Round.axial vector)

end Cartan.Spec
