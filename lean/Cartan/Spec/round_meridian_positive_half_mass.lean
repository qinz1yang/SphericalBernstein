import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalChamberOrbitChords
import Cartan.Lib.PatchHausdorffGramDensity

namespace Cartan.Spec

/-- Twice the Hausdorff mass of the positive round samples, divided by the parameter-plane Hausdorff normalization, equals the ordinary area of the round eight- or ten-sphere. -/
def round_meridian_positive_half_mass : Prop :=
  ∀ (k : ℕ), (k = 4 ∨ k = 6) → let meridian := Function.curry Cartan.PhysicalChamberOrbitChords.reference; (2 / (Cartan.PatchHausdorffArea.normalization (k + 4) : ℝ)) * (Cartan.area (Cartan.FoldedEndpointOrbits.positiveSamples k meridian)).toReal = (if k = 4 then 32 * Real.pi ^ 4 / 105 else 64 * Real.pi ^ 5 / 945)

end Cartan.Spec
