import Cartan.Defs
import Cartan.Lib.EquatorWeylDirections

namespace Cartan.Spec

/-- On each closed radial slice, a continuous invariant reflection-even field equals its continuous meridian profile evaluated at the folded determinant angle of the unit matrix direction. This includes the seam and the double eigenvalues. -/
def cartan_equator_folded_cubic_slice_profile : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ field : Cartan.Vec (k + 6) → ℝ, ContinuousOn field (Cartan.Round.inSpace (Cartan.Polar.equator k)) → (∀ rotation orthogonal, ∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), field (Cartan.act rotation orthogonal point) = field point) → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), field (Cartan.reflection k point) = field point) → ∀ beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ContinuousOn (Cartan.EquatorChamber.profile k field beta) (Set.Icc 0 (Real.pi / 6)) ∧ ∀ point : Cartan.Sphere 4, field (Cartan.EquatorWeyl.slicePoint k beta point.val) = Cartan.EquatorChamber.profile k field beta (Cartan.EquatorWeyl.foldedAngle point.val)

end Cartan.Spec
