import Cartan.Lib.MovingWindowForms

noncomputable section

open MeasureTheory

namespace Cartan.CylinderNodalTrial

def radialCoord (upper : ℝ) (cell : Cell .cylinder) (time : ℝ) : ℝ :=
  let start := Real.log (leftCut upper)
  start + (Real.log 16 - start) / 256 * (cell.row.val + time)

def angularCoord (cell : Cell .cylinder) (angle : ℝ) : ℝ :=
  Real.pi / (6 * 56) * (cell.col.val + angle)

def massFactor (param ref radial : ℝ) : ℝ :=
  Real.sqrt (MovingWindowForms.radialMass ref radial / MovingWindowForms.radialMass param radial)

def transport (param ref radial : ℝ) : ℝ :=
  (param - ref) * (6 * Real.exp (2 * radial) - 3) /
    (2 * (Real.exp (2 * radial) + param) * (Real.exp (2 * radial) + ref))

def interpolant (cell : Cell .cylinder) (coeff : Coords 14280) : Field ℝ :=
  fun time angle => ∑ node, coeff node * trialHat cell node time angle

def rectangleValue (moving : MovingData) (param shift upper : ℝ) (cell : Cell .cylinder)
    (height : ℝ × ℝ → ℝ) : ℝ :=
  let field : Field ℝ := fun radial label => height (radial, label)
  ∫ radial in (radialCoord upper cell 0)..(radialCoord upper cell 1),
    ∫ label in (angularCoord cell 0)..(angularCoord cell 1),
      let velocity : Coords 2 := ![timeRate param radial * derivAxis 0 field radial label,
        derivAxis 1 field radial label]
      MovingWindowForms.radialMass param radial * Real.cos (3 * label) *
        (shiftedForm moving param shift radial label).eval velocity (field radial label)

end Cartan.CylinderNodalTrial
