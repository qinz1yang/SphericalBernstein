import Cartan.Lib.FoldedChamberAreaPath
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Set MeasureTheory

namespace Cartan.FoldedAreaWindow

structure Window where
  timeLo : ℝ
  timeHi : ℝ
  labelLo : ℝ
  labelHi : ℝ
  time_lt : timeLo < timeHi
  label_pos : 0 < labelLo
  label_lt : labelLo < labelHi
  label_interior : labelHi < Real.pi / 6

def Window.sites (window : Window) : Set (ℝ × ℝ) :=
  Ioo window.timeLo window.timeHi ×ˢ Ioo window.labelLo window.labelHi

def Window.site (window : Window) (beta label : ℝ) : ℝ × ℝ :=
  (window.timeLo + (window.timeHi - window.timeLo) / (Real.pi / 2) * beta,
    window.labelLo + (window.labelHi - window.labelLo) / (Real.pi / 6) * label)

def Window.chart (window : Window) (param : ℝ) (sectionMap : Field (Vec 4))
    (height : Field ℝ) : Field (Vec 4) := fun beta label =>
  let site := window.site beta label
  Folded.physicalAngularGraph param sectionMap height (Folded.sectionBeta sectionMap site.1 site.2) site.2

def Window.integral (window : Window) (density : ℝ × ℝ → ℝ) : ℝ :=
  ∫ site in window.sites, density site

end Cartan.FoldedAreaWindow
