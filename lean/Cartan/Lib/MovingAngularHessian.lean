import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Cartan.Angular

open Cartan.Round

abbrev Parameter (dim : ℕ) := ℝ × Space dim
abbrev Family (dim : ℕ) := Parameter dim → Space (dim + 2)

def slice {dim : ℕ} {E : Type*} (field : Parameter dim → E) (time : ℝ) (base : Space dim) := field (time, base)

def velocity {dim : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (field : Parameter dim → E) (point : Parameter dim) := deriv (fun time => field (time, point.2)) point.1

def RegularFamily {dim : ℕ} (domain : Set (Parameter dim)) (position normal : Family dim) : Prop :=
  ContDiffOn ℝ ∞ position domain ∧ ContDiffOn ℝ ∞ normal domain ∧ ∀ point ∈ domain,
    ‖position point‖ = 1 ∧ Function.Injective (fderiv ℝ (slice position point.1) point.2) ∧
      NormalAt ⟨slice position point.1, point.2⟩ (normal point)

def productArea {dim : ℕ} (position : Family dim) (point : Parameter dim) : ℝ :=
  let chart := slice position point.1
  let speed := velocity position point
  Real.sqrt (metric chart point.2).det * Real.sqrt (1 + ‖speed - tangentPart chart point.2 speed‖ ^ 2)

def areaChange {dim : ℕ} (domain : Set (Parameter dim)) (position normal : Family dim)
    (weight : ℝ → ℝ) (height : Parameter dim → ℝ) (amplitude : ℝ) : ℝ :=
  let moved := fun point => normalPoint (position point) (normal point) (amplitude * height point)
  ∫ point in domain, weight point.1 * (productArea moved point - productArea position point)

def coefficient {dim : ℕ} (position normal : Family dim) (height : Parameter dim → ℝ) (point : Parameter dim) : ℝ :=
  let chart := slice position point.1
  let inverse := (metric chart point.2)⁻¹
  let operator := shape chart point.2 (normal point)
  let curvature := -operator.trace
  let squaredShape := (operator * operator).trace
  let normalSpeed := fun coord => ⟪velocity position coord, normal coord⟫_ℝ
  let speed := normalSpeed point
  let squaredLength := 1 + speed ^ 2
  let gradient := first (slice height point.1) point.2
  let speedGradient := first (slice normalSpeed point.1) point.2
  let shift := tangentCoeffs chart point.2 (velocity position point)
  let transported := velocity height point - ∑ index, gradient index * shift index
  let angleTerm := ∑ row, ∑ col, gradient row * inverse row col * gradient col
  let mixedTerm := ∑ row, ∑ col, speedGradient row * inverse row col * gradient col
  productArea position point * (transported ^ 2 / squaredLength ^ 2 + angleTerm / squaredLength +
    2 * curvature * speed * height point * transported / squaredLength +
    2 * speed * height point * mixedTerm / squaredLength + (curvature ^ 2 - squaredShape - dim) * height point ^ 2)

end Cartan.Angular
