import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- For an even field, the radial graph momentum vanishes on the nearby radial face and the angular graph momentum vanishes on the nearby angular face. -/
def polar_euler_face_flux_vanishing : Prop :=
  ∀ (domain : Set (ℝ × ℝ)) (density : Cartan.AxialFocalWeightedEuler.Density) (mass field : (ℝ × ℝ) → ℝ) (point : ℝ × ℝ), IsOpen domain → point ∈ domain → Cartan.AxialFocalWeightedEuler.RegularDensity domain density mass → Cartan.AxialFocalWeightedEuler.EvenAxes field → ContDiffAt ℝ 1 field point → |field point| < Cartan.AxialFocalWeightedEuler.width → let flux := fun base => Cartan.AxialFocalWeightedEuler.momentum density base (field base) (Cartan.AxialFocalWeightedEuler.slope field base); Filter.Eventually (fun base : ℝ × ℝ => (base.1 = 0 → (flux base).1 = 0) ∧ (base.2 = 0 → (flux base).2 = 0)) (nhds point)

end Cartan.Spec
