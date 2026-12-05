import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open MeasureTheory

namespace Cartan.Spectral

def stripEnergyError (height approx : ℝ × ℝ → ℝ) : ENNReal :=
  ∫⁻ point in (Set.univ : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal ((1 - point.2) * ((height point - approx point) ^ 2 +
      ‖fderiv ℝ height point - fderiv ℝ approx point‖ ^ 2))

end Cartan.Spectral
