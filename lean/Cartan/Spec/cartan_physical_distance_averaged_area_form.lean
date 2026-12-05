import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- There exists a symmetric bilinear form whose diagonal differs from D−P by at most (D+P)/256. Its pairing with the solution equals time times the trace load and obeys the certified mass norm bound. -/
def cartan_physical_distance_averaged_area_form : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → (∀ model : Cartan.PhysicalDistanceMassForms.FiberModel k, Cartan.PhysicalDistanceMassForms.ModelAgrees model center → Cartan.PhysicalDistanceMassForms.HasFiberEstimates (k + 4) → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceMassForms.SignedHeight k center), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height.val → Cartan.PhysicalDistanceHomotopy.Gate k center height.val (1 / 2000) → ∃ form : Cartan.PhysicalDistanceMassForms.SignedHeight k center →ₗ[ℝ] Cartan.PhysicalDistanceMassForms.SignedHeight k center →ₗ[ℝ] ℝ, (∀ left right, form left right = form right left) ∧ (∀ v, |form v v - (Cartan.PhysicalDistanceMassForms.gradientEnergy v - Cartan.PhysicalDistanceMassForms.potentialEnergy v)| ≤ (Cartan.PhysicalDistanceMassForms.gradientEnergy v + Cartan.PhysicalDistanceMassForms.potentialEnergy v) / 256) ∧ ∀ v, form height v = (time : ℝ) * Cartan.PhysicalDistanceMassForms.traceLoad v ∧ |form height v| ≤ Cartan.PhysicalDistanceMassForms.traceBound k * Real.sqrt (Cartan.PhysicalDistanceMassForms.massPair v v))

end Cartan.Spec
