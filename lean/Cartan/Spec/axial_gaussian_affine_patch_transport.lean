import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- The affine projection covers the Gaussian image and sends every source patch at positive height to a valid affine patch, after restricting its domain. -/
def axial_gaussian_affine_patch_transport : Prop :=
  ∀ (surface : Set (Cartan.Sphere 6)), Set.SurjOn (fun point => (Real.sqrt 3 / Cartan.Round.axial point) • Cartan.Round.horizontal point) (Cartan.Axial.positivePart surface) (Cartan.Axial.gaussianImage surface) ∧ ∀ point ∈ Cartan.Axial.positivePart surface, ∀ patch : Cartan.Round.Patch 5 7, patch.At (Cartan.Round.inSpace surface) point → (Cartan.Round.Patch.mk (fun base => (Real.sqrt 3 / Cartan.Round.axial (patch.chart base)) • Cartan.Round.horizontal (patch.chart base)) patch.base).At (Cartan.Axial.gaussianImage surface) ((Real.sqrt 3 / Cartan.Round.axial point) • Cartan.Round.horizontal point)

end Cartan.Spec
