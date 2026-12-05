import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- If a real bilinear form is bounded in a seminorm, its pullback by a linear map with seminorm-dense image has a negative plane of every finite dimension realized by the original form. -/
def spectral_negative_plane_seminorm_density : Prop :=
  ∀ (Source Target : Type) [AddCommGroup Source] [Module ℝ Source] [AddCommGroup Target] [Module ℝ Target] (size : Seminorm ℝ Source) (pairing : LinearMap.BilinForm ℝ Source) (embed : Target →ₗ[ℝ] Source) (bound : ℝ), 0 ≤ bound → (∀ first second, |pairing first second| ≤ bound * size first * size second) → (∀ (test : Source) (tolerance : ℝ), 0 < tolerance → ∃ approx : Target, size (test - embed approx) < tolerance) → ∀ count : ℕ, Cartan.Spectral.HasNegativePlane (fun test => pairing test test) count → Cartan.Spectral.HasNegativePlane (fun test => pairing (embed test) (embed test)) count

end Cartan.Spec
