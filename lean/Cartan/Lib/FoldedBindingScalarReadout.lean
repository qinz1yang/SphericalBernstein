import Cartan.Lib.CylinderLiftCoordinates
import Cartan.Lib.FoldedSharpLevelCoordinates

noncomputable section

namespace Cartan.FoldedBindingScalarReadout

def capPoint {dim : ℕ} (axis : Vec dim) (block : Vec 6) : Vec (dim + 6) :=
  Round.join (Real.sqrt (1 - ‖block‖ ^ 2) • axis) block

def vertical (point : AngularCylinder.Point 6) : ℝ := point.2 (Fin.last 5)

def dividedScalar (field : Vec 6 → ℝ) (point : AngularCylinder.Point 6) : ℝ :=
  field (Cylinder.warp point.1 • point.2) / Cylinder.warp point.1

end Cartan.FoldedBindingScalarReadout
