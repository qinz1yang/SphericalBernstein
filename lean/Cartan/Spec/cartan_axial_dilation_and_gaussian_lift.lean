import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- For a reflected two-sided hypersurface in the hemisphere, axial dilation and rotation give the lifted curvature and area density, full stationarity of a compact lift, and the continuous face value. At zero scale the same equation is precisely compactly supported Gaussian stationarity of the affine section. -/
def cartan_axial_dilation_and_gaussian_lift : Prop :=
  Cartan.Round.StationarityCriterion → (∀ k : ℕ, 1 ≤ k → Cartan.Polar.EvenRadialExtension k) → ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → (∀ d : ℝ, d ∈ Set.Icc 0 1 → Cartan.Axial.faceLimit d surface normal) ∧ (Cartan.Axial.GaussianStationary (Cartan.Axial.gaussianImage surface) ↔ ∀ point ∈ Cartan.Axial.positivePart surface, Cartan.Axial.force 0 surface normal point = 0) ∧ ∀ k : ℕ, 4 ≤ k → Cartan.Axial.LiftGeometry k surface normal ∧ (surface.Nonempty → IsCompact surface → (Cartan.stationary (Cartan.Axial.lift k surface) ↔ ∀ point ∈ Cartan.Axial.positivePart surface, Cartan.Axial.force (Cartan.Axial.parameter k) surface normal point = 0))

end Cartan.Spec
