import Cartan.Lib.FoldedForcingAndIndex

noncomputable section

open MeasureTheory Set

namespace Cartan.MovingWindowForms

def coefficientControl (moving : MovingData) (param shift : ℝ) : Prop :=
  (∀ velocity value, ContinuousOn (fun point : ℝ × ℝ =>
    (shiftedForm moving param shift point.1 point.2).eval velocity value)
    ((univ : Set ℝ) ×ˢ Ioo 0 (Real.pi / 6))) ∧
  ∃ bound : ℝ, 0 ≤ bound ∧ ∀ logq label, label ∈ Ioo 0 (Real.pi / 6) →
    ∀ (velocity : Coords 2) (value : ℝ),
      |(shiftedForm moving param shift logq label).eval velocity value| ≤
        bound * (velocity 0 ^ 2 + velocity 1 ^ 2 + value ^ 2)

def radialMass (param logq : ℝ) : ℝ := timeWeight param logq / timeRate param logq

def sliceValue (moving : MovingData) (param shift : ℝ) (height : ℝ × ℝ → ℝ) (logq : ℝ) : ℝ :=
  let field : Field ℝ := fun radial label => height (radial, label)
  ∫ label in (0 : ℝ)..(Real.pi / 6),
    let velocity : Coords 2 := ![timeRate param logq * derivAxis 0 field logq label,
      derivAxis 1 field logq label]
    radialMass param logq * Real.cos (3 * label) *
      (shiftedForm moving param shift logq label).eval velocity (field logq label)

def windowMinus (moving : MovingData) (param upper : ℝ) (test : Folded.chamberTests) : ℝ :=
  let start := Real.log (leftCut upper)
  (∫ logq in start..(Real.log 16), sliceValue moving param (-1/256) test.val logq) -
    tailExponent upper / 4 * timeWeight param start *
      ∫ label in (0 : ℝ)..(Real.pi / 6), Real.cos (3 * label) * test.val (start, label) ^ 2

def cellHeight (param ref upper : ℝ) (cell : Cell .cylinder) (test : Folded.chamberTests) : Field ℝ :=
  fun time angle =>
    let start := Real.log (leftCut upper)
    let logq := start + (Real.log 16 - start) / 256 * (cell.row.val + time)
    let label := Real.pi / (6 * 56) * (cell.col.val + angle)
    √(radialMass param logq / radialMass ref logq) * test.val (logq, label)

def adjustedValue (moving : MovingData) (param ref upper : ℝ) (flux : Flux)
    (test : Folded.chamberTests) : ℝ :=
  ∑ cell : Cell .cylinder,
    let height := cellHeight param ref upper cell test
    cellBilinear (cylinderCellForm moving param ref upper (-1/256) flux true cell)
      cell.weight height height

def lipschitzTests : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ {height | (∃ bound : NNReal, LipschitzWith bound height) ∧
    HasCompactSupport height ∧ ∀ logq : ℝ, height (logq, 0) = 0}

def lipschitzValue (moving : MovingData) (param shift : ℝ) (test : lipschitzTests) : ℝ :=
  ∫ logq : ℝ, sliceValue moving param shift test.val logq

end Cartan.MovingWindowForms
