import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- Seam vanishing, angular energy and the cylinder trace bounds give a quantitative uniform height estimate on the core strip, including at d=0. The adjustable comparison gives Proposition 8 with its printed constants and permits the changes of width, energy density and speed in Proposition 13 and Corollary 14. -/
def signed_strip_energy_height_comparison : Prop :=
  ∀ (size : ℕ), 2 ≤ size → ∀ (graph : Cartan.AngularCylinder.LevelGraph size) (param : ℝ) (meridian : ℝ × ℝ → Cartan.AngularCylinder.Vector size) (speed curvature traceSize width divisor energy force : ℝ), param ∈ Set.Icc 0 1 → 1 ≤ speed → 0 ≤ curvature → 0 ≤ traceSize → 0 < width → width ≤ 1 / 128 → 0 < divisor → 0 ≤ energy → force ∈ Set.Icc 0 1 → traceSize * width ^ 2 < Cartan.AngularCylinder.stripResponse speed curvature width → Cartan.AngularCylinder.SignedStrip graph param meridian speed curvature traceSize force → Cartan.AngularCylinder.angularEnergy param divisor (fun label => graph.distance (label.1, meridian label)) ≤ energy ^ 2 → ∀ point ∈ graph.carrier, point.1 ∈ Cartan.AngularCylinder.timeStrip param (3 / 8) 11 → |graph.distance point| ≤ Cartan.AngularCylinder.stripHeight speed curvature traceSize width divisor energy force ∧ (speed ≤ 2 → curvature ≤ 5 → traceSize ≤ 31 → width = 1 / 256 → divisor ≤ 64 → |graph.distance point| ≤ (129 / 128) * (1 / 2 ^ 41 + 2 ^ 17 * energy) + force / 2048)

end Cartan.Spec
