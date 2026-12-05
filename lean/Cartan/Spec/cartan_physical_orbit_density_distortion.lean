import Cartan.Defs
import Cartan.Lib.PhysicalChamberChords
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- In positive axial dimension dim, suppose positive constants lower and upper bound physical orbit-sample chord lengths relative to source chord lengths on the closed half chamber. If the meridian area factor at an interior point is between lower^2 sin(beta) and upper^2 sin(beta), then the source density there is positive and the signed physical density lies between lower^(dim + 4) and upper^(dim + 4) times that source density. -/
def cartan_physical_orbit_density_distortion : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (lower upper : ℝ), 0 < dim → 0 < lower → 0 < upper → Cartan.PhysicalChamberChords.ControlsChords dim center lower upper → ∀ beta label, Cartan.interior beta label → let geom := Cartan.PhysicalChamberForms.geometry dim center beta label; let source := Cartan.PhysicalChamberForms.sourceDensity dim beta label; lower ^ 2 * Real.sin beta ≤ Real.sqrt geom.metric.det → Real.sqrt geom.metric.det ≤ upper ^ 2 * Real.sin beta → 0 < source ∧ lower ^ (dim + 4) * source ≤ geom.density ∧ geom.density ≤ upper ^ (dim + 4) * source

end Cartan.Spec
