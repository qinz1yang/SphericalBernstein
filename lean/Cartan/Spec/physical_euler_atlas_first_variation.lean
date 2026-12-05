import Cartan.Defs
import Cartan.Lib.PhysicalEulerAtlas

namespace Cartan.Spec

/-- An ambient field with the normalized chart Euler trace pairs with every signed test as the calibrated graph area derivative minus its zero-height forcing. -/
def physical_euler_atlas_first_variation : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (atlas : Cartan.PhysicalSchauderAtlas.Atlas (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (time : ℝ) (height value : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, |height point| < 1 / 1024) → Set.EqOn value (Cartan.PhysicalEulerAtlas.field atlas normal time height) (Cartan.PhysicalDistanceSchauder.centerSet k center) → Cartan.PhysicalDistanceSchauder.RepresentsEulerValue k center time height value

end Cartan.Spec
