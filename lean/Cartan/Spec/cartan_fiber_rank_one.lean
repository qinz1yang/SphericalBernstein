import Cartan.Defs
import Cartan.Lib.PhysicalFiberCoordinateData

namespace Cartan.Spec

/-- For a positive two-dimensional diagonal parallel factor and a meridian covector, compute the square root of the determinant and the inverse quadratic form of the resulting rank-one Gram update. -/
def cartan_fiber_rank_one : Prop :=
  ∀ (factor slope : Cartan.Coords 2), (∀ index, 0 < factor index) → let gram := Cartan.PhysicalFiberCoordinateData.graphGram factor slope; let square := Cartan.PhysicalFiberCoordinateData.slopeSquare factor slope; Real.sqrt gram.det = (factor 0 * factor 1) * Real.sqrt (1 + square) ∧ Cartan.quadratic gram⁻¹ slope = square / (1 + square)

end Cartan.Spec
