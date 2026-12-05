import Cartan.Defs
import Cartan.Lib.EquatorWeylDirections

namespace Cartan.Spec

/-- For a continuous axially invariant field, cone integration on the horizontal sphere separates into the axial direction mass and a radial integral of matrix direction integrals. The radial density is sin(beta)^4 cos(beta)^(k-1). -/
def cartan_equator_axial_cone_join : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∃ scale : ℝ, 0 < scale ∧ ∀ field : Cartan.Vec (k + 6) → ℝ, ContinuousOn field (Cartan.Round.inSpace (Cartan.Polar.equator k)) → (∀ orthogonal, ∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), field (Cartan.act 1 orthogonal point) = field point) → Cartan.EquatorWeyl.directionIntegral (k + 5) (fun point => field (Cartan.Round.appendReal point.val 0)) = scale * ∫ beta in (0 : ℝ)..(Real.pi / 2), (Cartan.EquatorChamber.angularWeight k beta * Real.sin beta ^ 2) * Cartan.EquatorWeyl.directionIntegral 5 (fun point => field (Cartan.EquatorWeyl.slicePoint k beta point.val))

end Cartan.Spec
