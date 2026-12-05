import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy

namespace Cartan.Spec

/-- The equatorial Hausdorff integral of any continuous invariant, reflection-even field equals a positive dimensional constant times its half-chamber integral with weight sin(beta)^4 cos(beta)^(k-1) cos(3 angle). -/
def cartan_equator_folded_weyl_integral : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∃ factor : ℝ, 0 < factor ∧ ∀ field : Cartan.Vec (k + 6) → ℝ, ContinuousOn field (Cartan.Round.inSpace (Cartan.Polar.equator k)) → (∀ rotation orthogonal, ∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), field (Cartan.act rotation orthogonal point) = field point) → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), field (Cartan.reflection k point) = field point) → Cartan.EquatorChamber.areaIntegral k field = factor * Cartan.chamberIntegral (Cartan.EquatorChamber.weightedProfile k field)

end Cartan.Spec
