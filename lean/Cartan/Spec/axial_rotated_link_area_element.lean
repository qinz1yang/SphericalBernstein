import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- In any positive-height source patch the horizontal lifted area element times the fiber radius to the fiber dimension is the explicit compact weight times the source area element and the scale to the power five halves. -/
def axial_rotated_link_area_element : Prop :=
  ∀ dim : ℕ, 4 ≤ dim → ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7), 0 < Cartan.Round.axial point → ∀ patch : Cartan.Round.Patch 5 7, patch.At (Cartan.Round.inSpace surface) point → ∀ normalVector : Cartan.Round.Space 7, Cartan.Round.NormalAt patch normalVector → ∀ direction : Cartan.Round.Space dim, ‖direction‖ = 1 → let scale := Cartan.Axial.parameter dim; (Cartan.Round.axial point / (Real.sqrt scale * Cartan.Axial.dilationLength scale (Cartan.Round.axial point))) ^ (dim - 1) * Cartan.Axial.areaElement (fun base => Cartan.Axial.liftPoint scale (patch.chart base) direction) patch.base = scale ^ (5 / 2 : ℝ) * Cartan.Axial.compactWeight scale (Cartan.Round.axial point) (Cartan.Round.axial normalVector) * Cartan.Axial.areaElement patch.chart patch.base

end Cartan.Spec
