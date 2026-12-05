import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.EllipticInteriorRegularity

namespace Cartan.Spec

/-- Every gated solution on the fixed center has an ambient representative with a uniform first derivative Hölder bound. The representative agrees with the given height on the entire center. -/
def cartan_physical_distance_slope_representatives : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∃ exponent bound : ℝ, 0 < exponent ∧ exponent ≤ 1 ∧ 0 ≤ bound ∧ ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → ∃ representative : Cartan.PhysicalDistanceHomotopy.Height k, Set.EqOn representative height (Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center)) ∧ Cartan.EllipticRegularity.HolderJetBound Set.univ 1 exponent bound representative

end Cartan.Spec
