import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Cartan.Folded

def compactForceBounds (data : MovingData) (param : ℝ) : Prop :=
  forcingEnergy data param < ENNReal.ofReal (((1 : ℝ) / 2 ^ 52) ^ 2) ∧
  ∃ scalar gradient : ℝ, 0 ≤ scalar ∧ 0 ≤ gradient ∧ 2 * scalar < 1 / 2 ^ 30 ∧
    16 * scalar + 8 * gradient < 1 / 128 ∧
    ∀ radial angular, unitSquare radial angular →
      |√(radial * angular) * strippedTrace data param radial angular| ≤ scalar ∧
      ‖traceGrad (strippedTrace data param) radial angular‖ ≤ gradient

def chamberTests : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ {test | ContDiff ℝ ∞ test ∧ HasCompactSupport test ∧
    tsupport test ⊆ (univ : Set ℝ) ×ˢ Ioo 0 (Real.pi / 6)}

def shiftedIntegral (data : MovingData) (param shift : ℝ) (test : chamberTests) : ℝ :=
  let height : Field ℝ := fun logq label => test.val (logq, label)
  ∫ logq : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6),
    let rate := timeRate param logq
    let velocity : Coords 2 := ![rate * derivAxis 0 height logq label, derivAxis 1 height logq label]
    timeWeight param logq / rate * (3 * Real.cos (3 * label)) *
      (shiftedForm data param shift logq label).eval velocity (height logq label)

def signedIndexBounds (data : MovingData) (param : ℝ) : Prop :=
  Spectral.BracketsIndex 2 (shiftedIntegral data param (-(1 / 256)))
    (shiftedIntegral data param (1 / 256))

end Cartan.Folded
