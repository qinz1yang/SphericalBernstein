import Cartan.Defs
import Cartan.Lib.PhysicalGraphRaySamples

namespace Cartan.Spec

/-- In smooth tube coordinates, a C4 graph strictly inside the tube is embedded and has a C3 spherical unit normal along it with positive pairing against its base ray. -/
def round_positive_normal_on_height_graph : Prop :=
  ∀ (k : ℕ) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField k) (radius : ℝ) (height : Cartan.Sphere (k + 4) → ℝ), Cartan.PhysicalTubeTransfer.NormalEmbedding Cartan.Round.smoothOrder Cartan.Round.smoothOrder base baseNormal → Cartan.Round.TubeCoordinates (Set.range base) baseNormal radius → ContMDiff (modelWithCornersSelf ℝ (Cartan.Vec (k + 4))) (modelWithCornersSelf ℝ ℝ) 4 height → (∀ foot, |height foot| < radius) → ∃ (graph : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 graph normal ∧ (∀ foot, (graph foot).val = Cartan.Round.normalPoint (base foot).val (baseNormal (base foot).val) (height foot)) ∧ (∀ foot, 0 < inner ℝ (normal (graph foot).val) (Cartan.PhysicalGraphRaySamples.rayAlong base baseNormal height foot))

end Cartan.Spec
