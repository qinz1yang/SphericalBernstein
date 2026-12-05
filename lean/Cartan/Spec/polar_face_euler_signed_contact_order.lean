import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- At a signed local contact of two even heights, convexity in slope orders their filled Euler values. A collapsed coordinate contributes its nonnegative multiplicity times the corresponding diagonal slope-Hessian coefficient and signed height curvature. -/
def polar_face_euler_signed_contact_order : Prop :=
  ∀ (order : ℕ) (domain : Set (ℝ × ℝ)) (density : Cartan.AxialFocalWeightedEuler.Density) (mass left right : ℝ × ℝ → ℝ) (point : ℝ × ℝ) (amp : ℝ), IsOpen domain → point ∈ domain → Cartan.AxialFocalWeightedEuler.RegularDensity domain density mass → Cartan.AxialFocalWeightedEuler.EvenAxes left → Cartan.AxialFocalWeightedEuler.EvenAxes right → ContDiffAt ℝ 2 left point → ContDiffAt ℝ 2 right point → left point = right point → |left point| < Cartan.AxialFocalWeightedEuler.width → amp ≠ 0 → IsLocalMax (fun base => amp * (left base - right base)) point → amp * (Cartan.AxialFocalWeightedEuler.faceEuler order density mass left point - Cartan.AxialFocalWeightedEuler.faceEuler order density mass right point) ≤ 0

end Cartan.Spec
