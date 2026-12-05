import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- The normalized horizontal projection of the spherical unit normal is an affine unit normal. In the transported chart, the Gaussian weighted trace is the zero-scale source force times the positive factor y/(√3 √(1−b²)). -/
def axial_gaussian_affine_weighted_trace : Prop :=
  ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7), point ∈ Cartan.Axial.positivePart surface → ∀ (patch : Cartan.Round.Patch 5 7), patch.At (Cartan.Round.inSpace surface) point → ∀ normal : Cartan.Round.Space 7, Cartan.Round.NormalAt patch normal → let chart := fun base => (Real.sqrt 3 / Cartan.Round.axial (patch.chart base)) • Cartan.Round.horizontal (patch.chart base); let length := Real.sqrt (1 - Cartan.Round.axial normal ^ 2); let nu := length⁻¹ • Cartan.Round.horizontal normal; 0 < length ∧ ‖nu‖ = 1 ∧ (∀ index, @inner ℝ _ _ (Cartan.Round.first chart patch.base index) nu = 0) ∧ Cartan.Round.mean chart patch.base nu + @inner ℝ _ _ (chart patch.base) nu = Cartan.Round.axial point / (Real.sqrt 3 * length) * Cartan.Axial.forceAt 0 patch normal

end Cartan.Spec
