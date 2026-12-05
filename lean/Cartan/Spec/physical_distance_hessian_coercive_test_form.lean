import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- A positive mass shift of the actual second area variation is a symmetric bilinear form on signed tests. Its diagonal is bounded above and below by positive multiples of the center energy. -/
def physical_distance_hessian_coercive_test_form : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000) → Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 2 height → ∃ shift : ℝ, 0 < shift ∧ ∃ form : Cartan.PhysicalHessianEnergyCore.Form (Cartan.PhysicalHessianEnergyCore.Test k center), Cartan.PhysicalHessianEnergyCore.ShiftedForm height shift form

end Cartan.Spec
