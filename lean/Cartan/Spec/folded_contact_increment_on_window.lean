import Cartan.Defs
import Cartan.Lib.FoldedAreaWindow

namespace Cartan.Spec

/-- The iterated contact increment equals three times the difference of the two integrable window masses whenever the rectangle contains the test support. -/
def folded_contact_increment_on_window : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (test : Cartan.Folded.chamberTests) (window : Cartan.FoldedAreaWindow.Window), tsupport test.val ⊆ window.sites → ∀ amp : ℝ, let density := Cartan.FoldedChamberAreaPath.lineDensity param sectionMap height test; MeasureTheory.IntegrableOn (density amp) window.sites → MeasureTheory.IntegrableOn (density 0) window.sites → Cartan.FoldedChamberAreaPath.contactIncrement param sectionMap height test amp = 3 * (window.integral (density amp) - window.integral (density 0))

end Cartan.Spec
