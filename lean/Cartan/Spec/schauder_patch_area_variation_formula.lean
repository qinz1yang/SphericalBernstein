import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- For an ambient lift of a compact chart test, the full first variation at a short height minus the weighted variation at zero is the chart source and flux pairing. -/
def schauder_patch_area_variation_formula : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center), let domain := Cartan.PhysicalSchauderAtlas.ball (k + 4) 2; ContDiffOn ℝ 2 (Cartan.PhysicalSchauderAtlas.density patch.chart normal) (Cartan.PhysicalSchauderVariation.jetStrip domain) → ∀ (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k), ContDiff ℝ 2 height → Cartan.PhysicalSchauderVariation.inTube k center height → ∀ (test : Cartan.Vec (k + 4) → ℝ) (extension : Cartan.PhysicalDistanceHomotopy.Height k), ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ domain → ContDiff ℝ 2 extension → Cartan.PhysicalSchauderVariation.LiftsTest (Cartan.PhysicalDistanceSchauder.centerSet k center) patch.chart domain test extension → Cartan.PhysicalSchauderVariation.chartTestPairing patch.chart normal time (height ∘ patch.chart) domain test = Cartan.PhysicalSchauderVariation.fullFirstArea k center normal height extension - (1 - time) * Cartan.PhysicalSchauderVariation.fullFirstArea k center normal 0 extension

end Cartan.Spec
