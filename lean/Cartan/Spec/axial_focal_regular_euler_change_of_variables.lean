import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- Assume RegularDensity and Factors on an open domain containing the signed site coordinates. If the height has a continuous collar extension whose reflected representative is twice continuously differentiable at the site and whose absolute value there is below the tube width, its chamber trace equals the reflected weighted Euler expression on all sufficiently short positive inward steps. -/
def axial_focal_regular_euler_change_of_variables : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param : ℝ) (order : ℕ) (domain : Set (ℝ × ℝ)) (density : Cartan.AxialFocalWeightedEuler.Density) (mass : ℝ × ℝ → ℝ), IsOpen domain → Cartan.AxialFocalWeightedEuler.RegularDensity domain density mass → Cartan.AxialFocalWeightedEuler.Factors points param order domain density mass → ∀ site ∈ Cartan.AxialFocalWeightedEuler.sites, Cartan.AxialFocalWeightedEuler.coordinates site ∈ domain → ∀ (height : Cartan.Field ℝ) (value : ℝ × ℝ → ℝ), Cartan.FoldedAxialBarrierContact.ExtendsHeight height value → ContDiffAt ℝ 2 (Cartan.AxialFocalWeightedEuler.reflected value) (Cartan.AxialFocalWeightedEuler.coordinates site) → |value site| < Cartan.AxialFocalWeightedEuler.width → Filter.Eventually (fun step : ℝ => Cartan.contactTrace points param height (Real.log (site.1 + step)) (site.2 - step) = Cartan.AxialFocalWeightedEuler.faceEuler order density mass (Cartan.AxialFocalWeightedEuler.reflected value) (Cartan.AxialFocalWeightedEuler.inward site step)) Cartan.AxialFocalWeightedEuler.positiveSteps

end Cartan.Spec
