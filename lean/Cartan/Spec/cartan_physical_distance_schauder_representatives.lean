import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Spec.linear_nondivergence_interior_schauder

namespace Cartan.Spec

/-- Given the interior Schauder estimate and uniform first derivative Hölder control of a representative, the same solution trace has a gated ambient representative with uniformly Hölder second derivatives. -/
def cartan_physical_distance_schauder_representatives : Prop :=
  Cartan.Spec.linear_nondivergence_interior_schauder → ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (exponent bound : ℝ), 0 < exponent → exponent ≤ 1 → 0 ≤ bound → ∃ beta cap : ℝ, 0 < beta ∧ beta ≤ 1 ∧ 0 ≤ cap ∧ ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → (∃ first : Cartan.PhysicalDistanceHomotopy.Height k, Set.EqOn first height (Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center)) ∧ Cartan.EllipticRegularity.HolderJetBound Set.univ 1 exponent bound first) → ∃ representative : Cartan.PhysicalDistanceHomotopy.Height k, Set.EqOn representative height (Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center)) ∧ Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) representative ∧ Cartan.PhysicalDistanceHomotopy.Gate k center representative (1 / 2000) ∧ Cartan.EllipticRegularity.HolderJetBound Set.univ 2 beta cap representative

end Cartan.Spec
