import Cartan.Lib.AngularForcingDensities

noncomputable section

namespace Cartan.AngularResidual

open Cartan.Round Cartan.Axial

def componentSlope (scale height component : ℝ) : ℝ :=
  deriv (compactWeight scale height) component

def velocity (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) (point : Space 7) : Space 7 :=
  let projected := sliceProjection normal point
  appendReal ((speed point * ‖horizontal point‖ / ‖projected‖) • projected) 0

def normalSpeed (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) (point : Space 7) : ℝ :=
  ‖horizontal point‖ * ‖sliceProjection normal point‖ * speed point

def flux (scale : ℝ) (normal : Space 7 → Space 7) (speed : Space 7 → ℝ)
    (point : Space 7) : Space 7 :=
  let height := axial point
  let component := axial (normal point)
  let amplitude := normalSpeed normal speed point
  let tangentVelocity := velocity normal speed point - amplitude • normal point
  let heightGradient := axis (Fin.last 6) - height • point - component • normal point
  compactWeight scale height component • tangentVelocity -
    (amplitude * componentSlope scale height component) • heightGradient

def surfaceTrace (surface : Set (Cartan.Sphere 6)) (field : Space 7 → Space 7)
    (point : Cartan.Sphere 6) : ℝ :=
  let patch := patchAt 5 (inSpace surface) point.val
  let inverse := (metric patch.chart patch.base)⁻¹
  ∑ row, ∑ col, inverse row col *
    inner ℝ (first (field ∘ patch.chart) patch.base row) (first patch.chart patch.base col)

def materialRate (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7)
    (speed : Space 7 → ℝ) (point : Cartan.Sphere 6) : ℝ :=
  let patch := patchAt 5 (inSpace surface) point.val
  let height := axial point.val
  let component := axial (normal point.val)
  let coeff := tangentCoeffs patch.chart patch.base (axis (Fin.last 6))
  let normalDerivative := ∑ index, coeff index *
    inner ℝ (first (velocity normal speed ∘ patch.chart) patch.base index) (normal point.val)
  compactWeight scale height component * surfaceTrace surface (velocity normal speed) point -
    componentSlope scale height component * (height * normalSpeed normal speed point.val + normalDerivative)

def forcingIntegrand (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7)
    (speed : Space 7 → ℝ) (point : Cartan.Sphere 6) : ℝ :=
  let component := axial (normal point.val)
  ‖horizontal point.val‖ * ‖sliceProjection normal point.val‖ * force scale surface normal point.val *
    speed point.val * compactWeight scale (axial point.val) component / normalLength scale component ^ 2

end Cartan.AngularResidual
