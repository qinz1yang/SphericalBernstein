import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- Compactly supported Gaussian first variations of the affine section vanish exactly when the zero-scale force vanishes on the positive hemisphere. -/
def axial_affine_gaussian_force_criterion : Prop :=
  ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Round.Regular 5 (Cartan.Round.inSpace surface) → Cartan.Round.UnitNormal 5 (Cartan.Round.inSpace surface) normal → (Cartan.Axial.GaussianStationary (Cartan.Axial.gaussianImage surface) ↔ ∀ point ∈ Cartan.Axial.positivePart surface, Cartan.Axial.force 0 surface normal point = 0)

end Cartan.Spec
