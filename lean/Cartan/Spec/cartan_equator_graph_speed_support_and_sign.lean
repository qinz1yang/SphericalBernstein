import Cartan.Defs
import Cartan.Lib.EquatorNormalVariation

namespace Cartan.Spec

/-- If a signed deformation is a graph of principal heights near zero, its height speed vanishes off the deformation's compact support in the regular band, is invariant under the Cartan action, and is odd under reflection. -/
def cartan_equator_graph_speed_support_and_sign : Prop :=
  ∀ (k : ℕ) (family : ℝ × Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : ℝ × Cartan.Vec (k + 6) → ℝ), let base := Cartan.Round.inSpace (Cartan.Polar.equator k); let speed := Cartan.Polar.equatorHeightSpeed height; Cartan.Polar.SignedDeformation (Cartan.Polar.equator k) family → Filter.Eventually (fun time : ℝ => ∀ point ∈ base, |height (time, point)| < Real.pi / 2) (nhds (0 : ℝ)) → Filter.EventuallyEq (nhds (0 : ℝ)) (Cartan.Polar.variedSurface (Cartan.Polar.equator k) family) (fun time => Cartan.Round.graph (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) (fun point => height (time, point))) → (∃ support : Set (Cartan.Vec (k + 6)), IsCompact support ∧ support ⊆ base ∩ Cartan.Polar.regularBand k ∧ ∀ point ∈ base \ support, speed point = 0) ∧ (∀ rotation orthogonal, ∀ point ∈ base, speed (Cartan.act rotation orthogonal point) = speed point) ∧ ∀ point ∈ base, speed (Cartan.reflection k point) = -speed point

end Cartan.Spec
