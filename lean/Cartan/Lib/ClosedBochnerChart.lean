import Cartan.Lib.PhysicalDistanceBochnerForms

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Cartan.ClosedBochnerChart

open PhysicalChordGauge PhysicalDistanceBochnerForms

variable {dim amb : ℕ}

def slopeCoeffs (chart : Vec dim → Vec amb) (field : Vec dim → ℝ) (base : Vec dim) : Fin dim → ℝ :=
  (Round.metric chart base)⁻¹.mulVec (Round.first field base)

def slopePair (chart : Vec dim → Vec amb) (field test : Vec dim → ℝ) (base : Vec dim) : ℝ :=
  ∑ index, slopeCoeffs chart field base index * Round.first test base index

def covariantHessian (chart : Vec dim → Vec amb) (field : Vec dim → ℝ) (base : Vec dim) :
    Round.Square dim := fun row col =>
  Round.second field base row col - ∑ index,
    Round.tangentCoeffs chart base (Round.second chart base row col) index * Round.first field base index

def chartRemainder (chart : Vec dim → Vec amb) (field : Vec dim → ℝ) (scale : ℝ) (base : Vec dim) : ℝ :=
  let inverse := (Round.metric chart base)⁻¹
  let raised := inverse * covariantHessian chart field base
  let slope := slopeCoeffs chart field base
  let second := fun row col => Round.second chart base row col -
    Round.tangentPart chart base (Round.second chart base row col)
  let mixed := fun row => ∑ col, slope col • second row col
  let normalSlope := ∑ row, slope row • mixed row
  (raised * raised).trace + (∑ row, ∑ col, inverse row col *
    (inner ℝ (second row col) normalSlope - inner ℝ (mixed row) (mixed col))) +
    scale ^ 2 * slopePair chart field field base

def sourceValue (scale value testValue lap remainder testAlongSlope : ℝ) : ℝ :=
  2 * (testValue * (remainder - lap ^ 2 + scale ^ 2 * value * lap) - lap * testAlongSlope)

def ChartBalance (chart : Vec dim → Vec amb) (domain : Set (Vec dim)) (field : Vec dim → ℝ)
    (scale trace : ℝ) : Prop :=
  ∀ (test : Vec dim → ℝ) (support : Set (Vec dim)), IsCompact support → support ⊆ domain →
    ContDiffOn ℝ 2 test domain → (∀ base ∈ domain, base ∉ support → test base = 0) →
    (∫ base in domain, Axial.areaElement chart base *
      (slopePair chart field field base + (scale * field base) ^ 2 + trace ^ 2) *
      Round.laplace chart base test) =
    ∫ base in domain, Axial.areaElement chart base * sourceValue scale (field base) (test base)
      (Round.laplace chart base field) (chartRemainder chart field scale base)
      (slopePair chart field test base)

def surfaceSource (surface : Set (Vec amb)) (distance test : Vec amb → ℝ) (scale : ℝ) (point : Vec amb) : ℝ :=
  sourceValue scale (distance point) (test point) (testLaplacian surface distance point)
    (gaussRemainder surface distance scale point)
    (fderiv ℝ test point (tangentialGradient surface distance point))

def TestBalance (half : ℕ) (surface : Set (Vec amb)) (distance test : Vec amb → ℝ)
    (scale trace : ℝ) : Prop :=
  let measure := areaMeasure half surface
  let left := fun point => (gaugeEnergy surface distance scale point + trace ^ 2) *
    testLaplacian surface test point
  let right := surfaceSource surface distance test scale
  Integrable left measure ∧ Integrable right measure ∧ (∫ point, left point ∂measure) =
    ∫ point, right point ∂measure

end Cartan.ClosedBochnerChart
