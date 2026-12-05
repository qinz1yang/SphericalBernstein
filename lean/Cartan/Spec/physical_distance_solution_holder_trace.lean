import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- A gated classical solution agrees on the center with a globally bounded ambient function of class C^{2,1/8}. -/
def physical_distance_solution_holder_trace : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000) → Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 2 height

end Cartan.Spec
