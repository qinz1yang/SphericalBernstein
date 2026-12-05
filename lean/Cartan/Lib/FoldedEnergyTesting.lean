import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open MeasureTheory

namespace Cartan.FoldedEnergyTesting

open Folded SharpContinuation

def energyNorm (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : ℝ :=
  Real.sqrt (energySq param sectionMap height)

def UnitTest (param : ℝ) (sectionMap : Field (Vec 4)) (test : chamberTests) : Prop :=
  energyNorm param sectionMap (testField test) ≤ 1

def InTestClosure (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → ∃ test : chamberTests,
    energyNorm param sectionMap (height - testField test) < epsilon

def firstVariation (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (test : chamberTests) : ℝ :=
  let direction := testField test
  ∫ logq : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6), 3 * deriv (fun amp =>
    contactDensity (sectionSlice sectionMap) param logq label
      (height logq label + amp * direction logq label)
      (derivAxis 0 height logq label + amp * derivAxis 0 direction logq label)
      (derivAxis 1 height logq label + amp * derivAxis 1 direction logq label)) 0

def centerPairing (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (test : chamberTests) : ℝ :=
  deriv (fun scale : ℝ => firstVariation param sectionMap (scale • height) test) 0

end Cartan.FoldedEnergyTesting
