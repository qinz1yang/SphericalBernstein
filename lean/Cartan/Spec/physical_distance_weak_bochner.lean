import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- The prescribed trace bounds the Euclidean mean curvature vector and yields the integrated Bochner lower bound for squared gauge plus squared row trace. The test may be any twice continuously differentiable ambient function nonnegative on the graph. -/
def physical_distance_weak_bochner : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalChordGauge.GraphFacts k center normal height → let surface := Cartan.PhysicalChordGauge.graphSet k center normal height; let density := fun point => Cartan.PhysicalChordGauge.energy k center normal height point + Cartan.PhysicalChordGauge.traceCap k ^ 2; Cartan.PhysicalChordGauge.CurvatureBound surface (Cartan.PhysicalChordGauge.curvatureCap k) ∧ Cartan.PhysicalChordGauge.WeakBound (Cartan.PhysicalChordGauge.halfDim k) surface density (Cartan.PhysicalChordGauge.reaction k) (Cartan.PhysicalChordGauge.drift k)

end Cartan.Spec
