import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- The certified squared trace integral bounds the trace load against every signed test by the trace bound times its mass norm. -/
def physical_chamber_trace_load_dual_bound : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ test : Cartan.PhysicalDistanceMassForms.SignedHeight k center, |Cartan.PhysicalDistanceMassForms.traceLoad test| ≤ Cartan.PhysicalDistanceMassForms.traceBound k * Real.sqrt (Cartan.PhysicalDistanceMassForms.massPair test test)

end Cartan.Spec
