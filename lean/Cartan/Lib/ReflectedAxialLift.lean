import Cartan.Lib.RoundAxialCoordinates

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.Axial

open Cartan.Round

def Reflected (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) : Prop :=
  Regular 5 (inSpace surface) ∧ UnitNormal 5 (inSpace surface) normal ∧
    axisReflection '' inSpace surface = inSpace surface ∧
    ∀ point ∈ inSpace surface, normal (axisReflection point) = axisReflection (normal point)

def parameter (dim : ℕ) : ℝ := 3 / ((dim : ℝ) - 1)

def dilationLength (scale height : ℝ) := Real.sqrt (1 + (scale⁻¹ - 1) * height ^ 2)

def normalLength (scale component : ℝ) := Real.sqrt (1 - (1 - scale) * component ^ 2)

def liftPoint {dim : ℕ} (scale : ℝ) (point : Space 7) (direction : Space dim) : Space (dim + 6) :=
  (dilationLength scale (axial point))⁻¹ • join ((axial point / Real.sqrt scale) • direction) (horizontal point)

def lift (dim : ℕ) (surface : Set (Cartan.Sphere 6)) : Set (Cartan.Sphere (dim + 5)) :=
  {target | ∃ point ∈ inSpace surface, 0 ≤ axial point ∧ ∃ direction : Space dim,
    ‖direction‖ = 1 ∧ target.val = liftPoint (parameter dim) point direction}

def liftNormal {dim : ℕ} (scale : ℝ) (normal : Space 7) (direction : Space dim) : Space (dim + 6) :=
  (normalLength scale (axial normal))⁻¹ • join ((Real.sqrt scale * axial normal) • direction) (horizontal normal)

def bending (patch : Patch 5 7) (normal : Space 7) : ℝ :=
  let coeff := tangentCoeffs patch.chart patch.base (axis (Fin.last 6))
  ∑ row, ∑ col, coeff row * coeff col * secondForm patch.chart patch.base normal row col

def forceAt (scale : ℝ) (patch : Patch 5 7) (normal : Space 7) : ℝ :=
  let component := axial normal
  mean patch.chart patch.base normal - (1 - scale) / (1 - (1 - scale) * component ^ 2) * bending patch normal -
    3 * component / axial (patch.chart patch.base)

def force (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) (point : Space 7) :=
  forceAt scale (patchAt 5 (inSpace surface) point) (normal point)

def positivePart (surface : Set (Cartan.Sphere 6)) := {point ∈ inSpace surface | 0 < axial point}

def faceLimit (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) : Prop :=
  ∀ point ∈ inSpace surface, axial point = 0 → ∀ patch : Patch 5 7, patch.At (inSpace surface) point →
    Tendsto (force scale surface normal) (𝓝[positivePart surface] point)
      (𝓝 (mean patch.chart patch.base (normal point) + (2 + scale) * bending patch (normal point)))

def gaussianImage (surface : Set (Cartan.Sphere 6)) : Set (Space 6) :=
  (fun point => (Real.sqrt 3 / axial point) • horizontal point) '' positivePart surface

def areaElement {dim amb : ℕ} (chart : Space dim → Space amb) (base : Space dim) :=
  Real.sqrt (metric chart base).det

def gaussianElement (chart : Space 5 → Space 6) (base : Space 5) :=
  Real.exp (-‖chart base‖ ^ 2 / 2) * areaElement chart base

def GaussianStationary (surface : Set (Space 6)) : Prop :=
  Regular 5 surface ∧ ∀ (chart : Space 5 → Space 6) domain, ParametrizesOn surface chart domain →
    ∀ velocity : Space 5 → Space 6, ContDiff ℝ ∞ velocity → HasCompactSupport velocity → tsupport velocity ⊆ domain →
      HasDerivAt (fun time : ℝ => ∫ base in domain,
        gaussianElement (fun coord => chart coord + time • velocity coord) base - gaussianElement chart base) 0 0

def compactWeight (scale height component : ℝ) :=
  let radial := height⁻¹ ^ 2 - 1
  normalLength scale component * height⁻¹ ^ 6 *
    (if scale = 0 then Real.exp (-3 * radial / 2) else (1 + scale * radial) ^ (-3 - 3 / (2 * scale)))

def LiftGeometry (dim : ℕ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) : Prop :=
  let scale := parameter dim
  Regular (dim + 4) (inSpace (lift dim surface)) ∧
    ∀ point ∈ positivePart surface, ∀ direction : Space dim, ‖direction‖ = 1 →
    ∀ patch : Patch 5 7, patch.At (inSpace surface) point →
      (∀ target : Patch (dim + 4) (dim + 6), target.At (inSpace (lift dim surface)) (liftPoint scale point direction) →
        mean target.chart target.base (liftNormal scale (normal point) direction) =
          dilationLength scale (axial point) * forceAt scale patch (normal point) / normalLength scale (axial (normal point))) ∧
      (axial point / (Real.sqrt scale * dilationLength scale (axial point))) ^ (dim - 1) *
        areaElement (fun base => liftPoint scale (patch.chart base) direction) patch.base =
        scale ^ (5 / 2 : ℝ) * compactWeight scale (axial point) (axial (normal point)) * areaElement patch.chart patch.base

end Cartan.Axial
