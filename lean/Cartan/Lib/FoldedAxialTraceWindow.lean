import Cartan.Lib.FoldedAxialBarrierContact

noncomputable section

namespace Cartan.FoldedAxialTraceWindow

open Set FoldedAxialBarrierContact

def times (left : ℝ) := Icc left (Real.log (3 / 8))

def increment (points : Field (Vec 3)) (param logq label amp : ℝ) : ℝ :=
  contactTrace points param (trial amp) logq label - contactTrace points param 0 logq label

def FourJets (reference points : Field (Vec 3)) (left tolerance : ℝ) : Prop :=
  ∀ site ∈ times left ×ˢ Icc (0 : ℝ) (Real.pi / 6),
    ContDiffAt ℝ 4 (Function.uncurry reference) site ∧ ContDiffAt ℝ 4 (Function.uncurry points) site ∧
    ∀ order : ℕ, order ≤ 4 →
      ‖iteratedFDeriv ℝ order (Function.uncurry points) site -
        iteratedFDeriv ℝ order (Function.uncurry reference) site‖ ≤ tolerance

def numerator (points : Field (Vec 3)) (param logq label amp : ℝ) : ℝ :=
  let height := trial amp
  let lag := contactDensity points param
  let slopeX := derivAxis 0 height
  let slopeZ := derivAxis 1 height
  let first := fun xx zz => deriv (fun vel => lag xx zz (height xx zz) vel (slopeZ xx zz)) (slopeX xx zz)
  let second := fun xx zz => deriv (lag xx zz (height xx zz) (slopeX xx zz)) (slopeZ xx zz)
  let direct := deriv (fun arg => lag logq label arg (slopeX logq label) (slopeZ logq label)) (height logq label)
  derivAxis 0 first logq label + derivAxis 1 second logq label - direct

def centerDensity (points : Field (Vec 3)) (param logq label : ℝ) : ℝ :=
  timeWeight param logq / timeRate param logq * ‖derivAxis 1 points logq label‖ *
    ∏ index : Fin 3, sliceGap (points logq label) index

def coefficients (points : Field (Vec 3)) (param logq amp label : ℝ) : ℝ × ℝ :=
  (centerDensity points param logq label, deriv (numerator points param logq label) amp)

def VanishesAtWall (points : Field (Vec 3)) (param : ℝ) : Prop :=
  ∀ logq amp : ℝ, coefficients points param logq amp (Real.pi / 6) = 0

def AngularControl (reference points : Field (Vec 3)) (param left bound error : ℝ) : Prop :=
  ∀ logq ∈ times left, ∀ amp : ℝ, |amp| ≤ 1 / 2 ^ 20 → ∀ label ∈ Icc (0 : ℝ) (Real.pi / 6),
    let fitted := coefficients reference param logq amp
    let actual := coefficients points param logq amp
    DifferentiableAt ℝ (numerator reference param logq label) amp ∧
    DifferentiableAt ℝ (numerator points param logq label) amp ∧
    DifferentiableAt ℝ fitted label ∧ DifferentiableAt ℝ actual label ∧
    ‖deriv fitted label‖ ≤ bound ∧ ‖deriv actual label - deriv fitted label‖ ≤ error

end Cartan.FoldedAxialTraceWindow
