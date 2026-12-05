import Cartan.Defs
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- Suppose the axial dimension dim is at least two and the four-coordinate section is twice continuously differentiable, has norm one, and has a positive definite meridian metric and positive density throughout the open chamber. The density, inverse meridian metric and potential are continuous on the open chamber, and the potential is at least dim + 4 at each interior point. -/
def cartan_chamber_regular_coefficients_of_section : Prop :=
  ∀ (dim : ℕ) (points : Cartan.Field (Cartan.Vec 4)), 2 ≤ dim → ContDiffOn ℝ 2 (fun pair : ℝ × ℝ => points pair.1 pair.2) Cartan.PhysicalChamberForms.chamber → (∀ beta label, Cartan.interior beta label → ‖points beta label‖ = 1) → (∀ beta label, Cartan.interior beta label → let geom := Cartan.physicalGeometry dim points beta label; geom.metric.PosDef ∧ 0 < geom.density) → let geometry := Cartan.physicalGeometry dim points; (ContinuousOn (fun pair : ℝ × ℝ => (geometry pair.1 pair.2).density) Cartan.PhysicalChamberForms.chamber ∧ ContinuousOn (fun pair : ℝ × ℝ => (geometry pair.1 pair.2).metric⁻¹) Cartan.PhysicalChamberForms.chamber ∧ ContinuousOn (fun pair : ℝ × ℝ => (geometry pair.1 pair.2).potential) Cartan.PhysicalChamberForms.chamber) ∧ ∀ beta label, Cartan.interior beta label → (dim + 4 : ℕ) ≤ (geometry beta label).potential

end Cartan.Spec
