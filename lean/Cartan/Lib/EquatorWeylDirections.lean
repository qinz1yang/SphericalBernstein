import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.PolarSectionCoordinateBlocks

noncomputable section

open MeasureTheory

namespace Cartan.EquatorWeyl

def directionIntegral (dim : ℕ) (field : Metric.sphere (0 : Vec dim) 1 → ℝ) : ℝ :=
  ∫ point, field point ∂(volume : Measure (Vec dim)).toSphere

def slicePoint (dim : ℕ) (beta : ℝ) (matrixDir : Vec 5) : Vec (dim + 6) :=
  Round.join (Polar.axialRay dim (Real.cos beta)) (Round.appendReal (Real.sin beta • matrixDir) 0)

def cubic (point : Vec 5) : ℝ := 3 * Real.sqrt 6 * (frameMatrix point).det

def foldedAngle (point : Vec 5) : ℝ := Real.arcsin |cubic point| / 3

end Cartan.EquatorWeyl
