import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy

namespace Cartan.Spec

/-- The Dirichlet-minus-potential density of a signed speed is invariant and reflection-even. On the closed half chamber its weighted restriction uses the radial derivative squared and the angular derivative squared with inverse metric coefficient csc(beta)^2, with denominators canceled by the weight. -/
def cartan_equator_meridian_dirichlet_density : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ speed : Cartan.Vec (k + 6) → ℝ, Cartan.Polar.SignedEquatorTest k speed → let density := Cartan.EquatorChamber.energyDensity k speed; (∀ rotation orthogonal, ∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), density (Cartan.act rotation orthogonal point) = density point) ∧ (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), density (Cartan.reflection k point) = density point) ∧ ∀ beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ angle ∈ Set.Icc (0 : ℝ) (Real.pi / 6), Cartan.EquatorChamber.weightedProfile k density beta angle = Cartan.EquatorChamber.physicalDensity k (Cartan.EquatorChamber.profile k speed) beta angle

end Cartan.Spec
