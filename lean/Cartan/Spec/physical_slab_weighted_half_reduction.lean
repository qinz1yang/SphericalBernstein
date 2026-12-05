import Cartan.Defs
import Cartan.Lib.MeridianProfileLocalization
import Cartan.Lib.PhysicalGraphChamberProfile

namespace Cartan.Spec

/-- The positive half lies in the short signed graph. With null omitted faces, reflection and the sphere inclusion identify its raw weighted Hausdorff integral, doubled and normalized, with the full graph integral. -/
def physical_slab_weighted_half_reduction : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ base ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center), |height base| < 1 / 1024) → let graph := Cartan.PhysicalChordGauge.graphSet k center normal height; let meridian := Cartan.PhysicalDistanceHomotopy.displacedSection k center height; let measure := Cartan.PhysicalChordGauge.areaMeasure (Cartan.PhysicalChordGauge.halfDim k) graph; Cartan.PhysicalChordGauge.ClosedCharts (Cartan.PhysicalChordGauge.halfDim k) graph → measure (graph ∩ (Cartan.PhysicalGraphChamberProfile.principalSet k meridian)ᶜ) = 0 → Cartan.Round.inSpace (Cartan.FoldedEndpointOrbits.positiveSamples k meridian) ⊆ graph ∧ ∀ (weight : Cartan.Vec (k + 6) → ℝ) (profile : Cartan.Field ℝ), ContinuousOn weight graph → Cartan.PhysicalGraphChamberProfile.HasProfile k meridian weight profile → MeasureTheory.integral measure weight = (2 / (Cartan.PatchHausdorffArea.normalization (k + 4) : ℝ)) * Cartan.MeridianProfileLocalization.halfIntegral k meridian weight

end Cartan.Spec
