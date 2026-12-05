import Cartan.Lib.AngularForcingMeasure

noncomputable section

open MeasureTheory

namespace Cartan.Axial

open Cartan.Round

def interiorAreaMeasure (surface : Set (Cartan.Sphere 6)) : Measure (Cartan.Sphere 6) :=
  (μH[5] : Measure (Cartan.Sphere 6)).restrict (interior surface)

def angularDensityRate (scale : ℝ) (surface : Set (Cartan.Sphere 6))
    (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) (point : Cartan.Sphere 6) : ℝ :=
  let patch := patchAt 5 (inSpace surface) point.val
  let moved := fun (time : ℝ) (base : Space 5) =>
    angularDisplace normal (patch.chart base) (time * speed (patch.chart base))
  deriv (fun time => weightedElement scale (moved time) patch.base) 0 /
    areaElement patch.chart patch.base

def forcingBudgetDensity (scale : ℝ) (surface : Set (Cartan.Sphere 6))
    (normal : Space 7 → Space 7) (point : Cartan.Sphere 6) : ℝ :=
  ‖horizontal point.val‖ ^ 2 / normalLength scale (axial (normal point.val)) *
    force scale surface normal point.val ^ 2 * axial point.val ^ 3

def testMassDensity (scale : ℝ) (normal : Space 7 → Space 7) (speed : Space 7 → ℝ)
    (point : Cartan.Sphere 6) : ℝ :=
  compactWeight scale (axial point.val) (axial (normal point.val)) * speed point.val ^ 2

end Cartan.Axial
