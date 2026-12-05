import Cartan.Defs
import Cartan.Lib.FoldedAreaWindow
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- The physical meridian Gram integral on a pulled-back rectangle is the integral of the contact line density times the radial factor d squared times the square root of d. Both densities are integrable on their respective rectangles. -/
def folded_log_window_contact_mass : Prop :=
  ∀ (dim : ℕ), 8 ≤ dim → ∀ moving : Cartan.MovingData, let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ (test : Cartan.Folded.chamberTests) (amp : ℝ) (window : Cartan.FoldedAreaWindow.Window), let varied := Cartan.FoldedChamberAreaPath.oddLine height test amp; (∀ time label, label ∈ Cartan.SharpContinuation.labels → |varied time label| ≤ 1 / 2 ^ 18) → let meridian := window.chart param sectionMap varied; let density := Cartan.FoldedChamberAreaPath.lineDensity param sectionMap height test amp; MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry dim meridian site.1 site.2).density) Cartan.PhysicalChamberForms.chamber ∧ MeasureTheory.IntegrableOn density window.sites ∧ Cartan.chamberIntegral (fun beta label => (Cartan.physicalGeometry dim meridian beta label).density) = (param ^ 2 * Real.sqrt param) * window.integral density

end Cartan.Spec
