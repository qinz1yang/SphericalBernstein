import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open MeasureTheory

namespace Cartan.FoldedChamberAreaPath

open Folded SharpContinuation

def oddLine (height : Field ℝ) (test : chamberTests) (amp : ℝ) : Field ℝ :=
  fun logq label => height logq label + amp * (test.val (logq, label) - test.val (logq, -label))

def lineDensity (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (test : chamberTests) (amp : ℝ) (site : ℝ × ℝ) : ℝ :=
  let direction := testField test
  contactDensity (sectionSlice sectionMap) param site.1 site.2
    (height site.1 site.2 + amp * direction site.1 site.2)
    (derivAxis 0 height site.1 site.2 + amp * derivAxis 0 direction site.1 site.2)
    (derivAxis 1 height site.1 site.2 + amp * derivAxis 1 direction site.1 site.2)

def contactIncrement (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (test : chamberTests) (amp : ℝ) : ℝ :=
  let density := lineDensity param sectionMap height test
  ∫ logq : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6),
    3 * (density amp (logq, label) - density 0 (logq, label))

end Cartan.FoldedChamberAreaPath
