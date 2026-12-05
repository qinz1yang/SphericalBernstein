import Cartan.Defs
import Cartan.Lib.PhysicalChamberChords
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- In positive axial dimension, suppose the physical section is differentiable on the open chamber and positive constants lower and upper control its orbit-sample chord lengths on the closed half chamber relative to the source. At each interior point the meridian Gram matrix is positive definite, its area factor lies between lower^2 sin(beta) and upper^2 sin(beta), and its cometric on every covector lies between upper^(-2) and lower^(-2) times the source squared norm jet[0]^2 + (jet[1]/sin(beta))^2. -/
def cartan_physical_meridian_gram_distortion : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (lower upper : ℝ), 0 < dim → 0 < lower → 0 < upper → Cartan.PhysicalChamberChords.ControlsChords dim center lower upper → DifferentiableOn ℝ (fun pair : ℝ × ℝ => Cartan.physicalPoint center pair.1 pair.2) Cartan.PhysicalChamberForms.chamber → ∀ beta label, Cartan.interior beta label → let metric := (Cartan.PhysicalChamberForms.geometry dim center beta label).metric; metric.PosDef ∧ lower ^ 2 * Real.sin beta ≤ Real.sqrt metric.det ∧ Real.sqrt metric.det ≤ upper ^ 2 * Real.sin beta ∧ ∀ jet : Cartan.Coords 2, let square := jet 0 ^ 2 + (jet 1 / Real.sin beta) ^ 2; (upper ^ 2)⁻¹ * square ≤ Cartan.quadratic metric⁻¹ jet ∧ Cartan.quadratic metric⁻¹ jet ≤ (lower ^ 2)⁻¹ * square

end Cartan.Spec
