import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- For a twice continuously differentiable even height, the polar Euler expression extends continuously across both coordinate axes when the two normal momenta vanish on their respective faces. -/
def polar_face_euler_continuity : Prop :=
  ∀ (order : ℕ) (domain : Set (ℝ × ℝ)) (density : Cartan.AxialFocalWeightedEuler.Density) (mass field : ℝ × ℝ → ℝ) (point : ℝ × ℝ), IsOpen domain → point ∈ domain → Cartan.AxialFocalWeightedEuler.RegularDensity domain density mass → Cartan.AxialFocalWeightedEuler.EvenAxes field → ContDiffAt ℝ 2 field point → |field point| < Cartan.AxialFocalWeightedEuler.width → ContinuousAt (Cartan.AxialFocalWeightedEuler.faceEuler order density mass field) point

end Cartan.Spec
