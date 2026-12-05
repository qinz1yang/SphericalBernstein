import Cartan.Defs
import Cartan.Lib.EquatorNormalVariation

namespace Cartan.Spec

/-- Near time zero the images of a signed equator deformation are normal graphs. Their height vanishes initially, is smooth at the initial equator, and has a signed normal speed compactly supported in the regular band. -/
def cartan_signed_equator_deformation_normal_graph : Prop :=
  ∀ (k : ℕ) (family : ℝ × Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.Polar.SignedDeformation (Cartan.Polar.equator k) family → ∃ height : ℝ × Cartan.Vec (k + 6) → ℝ, (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), height (0, point) = 0) ∧ (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), ContDiffAt ℝ Cartan.Round.smoothOrder height (0, point)) ∧ Cartan.Polar.SignedEquatorTest k (Cartan.Polar.equatorHeightSpeed height) ∧ Filter.EventuallyEq (nhds (0 : ℝ)) (Cartan.Polar.variedSurface (Cartan.Polar.equator k) family) (fun time => Cartan.Round.graph (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) (fun point => height (time, point)))

end Cartan.Spec
