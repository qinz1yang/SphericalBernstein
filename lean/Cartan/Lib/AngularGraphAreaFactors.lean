import Cartan.Lib.MovingAngularHessian

noncomputable section

open scoped InnerProductSpace

namespace Cartan.Angular.GraphArea

open Cartan.Round

def graphDensity {dim : ℕ} (position normal : Family dim) (height : Parameter dim → ℝ)
    (point : Parameter dim) (amplitude : ℝ) : ℝ :=
  productArea (fun coord => normalPoint (position coord) (normal coord) (amplitude * height coord)) point

theorem graphDensity_zero {dim : ℕ} (position normal : Family dim) (height : Parameter dim → ℝ)
    (point : Parameter dim) : graphDensity position normal height point 0 = productArea position point := by
  simp [graphDensity, normalPoint]

def parallelFamily {dim : ℕ} (position normal : Family dim) (offset : ℝ) : Family dim :=
  fun point => normalPoint (position point) (normal point) offset

def sliceArea {dim : ℕ} (position : Family dim) (point : Parameter dim) : ℝ :=
  Real.sqrt (metric (slice position point.1) point.2).det

def normalSpeed {dim : ℕ} (position normal : Family dim) (point : Parameter dim) : ℝ :=
  ⟪velocity position point, normal point⟫_ℝ

def gradientPairing {dim : ℕ} (position : Family dim) (left right : Parameter dim → ℝ)
    (point : Parameter dim) : ℝ :=
  let inverse := (metric (slice position point.1) point.2)⁻¹
  let leftGradient := first (slice left point.1) point.2
  let rightGradient := first (slice right point.1) point.2
  ∑ row, ∑ col, leftGradient row * inverse row col * rightGradient col

def transportedDerivative {dim : ℕ} (position : Family dim) (height : Parameter dim → ℝ)
    (point : Parameter dim) : ℝ :=
  let shift := tangentCoeffs (slice position point.1) point.2 (velocity position point)
  let gradient := first (slice height point.1) point.2
  velocity height point - ∑ index, gradient index * shift index

end Cartan.Angular.GraphArea
