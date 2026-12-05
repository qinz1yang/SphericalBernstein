import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- In each full-dimensional chart, local probes for the shifted Hessian and the mass can be realized by the same signed test. The principal density is uniformly elliptic and C¹,⅛ and the potential and volume densities are C⁰,⅛. -/
def physical_distance_hessian_local_weak_coefficients : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (height : Cartan.PhysicalDistanceHomotopy.Height k) (shift : ℝ) (form : Cartan.PhysicalHessianEnergyCore.Form (Cartan.PhysicalHessianEnergyCore.Test k center)) (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas k center), Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000) → Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 2 height → Cartan.PhysicalHessianEnergyCore.ShiftedForm height shift form → Cartan.PhysicalHessianEnergyCore.Localizes atlas form

end Cartan.Spec
