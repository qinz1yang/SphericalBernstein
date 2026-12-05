import Cartan.Defs
import Cartan.Lib.PhysicalGraphChamberProfile

namespace Cartan.Spec

/-- If the omitted faces are null, the normalized Hausdorff integral of a continuous graph weight with a common profile on both signed halves equals the calibrated integral of that profile times displaced chamber density. -/
def physical_slab_graph_profile_integral : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ base ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center), |height base| < 1 / 1024) → let graph := Cartan.PhysicalChordGauge.graphSet k center normal height; let meridian := Cartan.PhysicalDistanceHomotopy.displacedSection k center height; let measure := Cartan.PhysicalChordGauge.areaMeasure (Cartan.PhysicalChordGauge.halfDim k) graph; Cartan.PhysicalChordGauge.ClosedCharts (Cartan.PhysicalChordGauge.halfDim k) graph → measure (graph ∩ (Cartan.PhysicalGraphChamberProfile.principalSet k meridian)ᶜ) = 0 → ∀ (weight : Cartan.Vec (k + 6) → ℝ) (profile : Cartan.Field ℝ), ContinuousOn weight graph → Cartan.PhysicalGraphChamberProfile.HasProfile k meridian weight profile → MeasureTheory.integral measure weight = Cartan.PhysicalChamberForms.calibration k * Cartan.chamberIntegral (fun beta label => (Cartan.physicalGeometry k meridian beta label).density * profile beta label)

end Cartan.Spec
