import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

namespace Cartan.FoldedRadialRowModel

open Folded

abbrev Values := Fin 96 → ℝ
abbrev Source := ℝ × ℝ
abbrev State := Source × Values
abbrev Jet := Values × Values

def rowState (rows : BandRows) (radial label : ℝ) : State :=
  ((radial, label), fun band => rows band (native splineScale radial))

def angle (data : MovingData) (point : State) : ℝ :=
  let sine := Real.sin (3 * point.1.2)
  seedAngle firstScale secondScale data.seed point.1.1 sine + (√(native splineScale point.1.1))^3 *
    ∑ band : Fin 96, legendre (2 * band.val + 1) sine * point.2 band

def scale (data : MovingData) (point : State) : ℝ :=
  let radial := point.1.1
  let sine := Real.sin (3 * point.1.2)
  let factors := baseFactors firstScale secondScale data.base radial (sine ^ 2)
  Real.cos (angle data point) / √factors.1 +
    Real.sin (angle data point) * (√radial)^3 * sine * factors.2.2 / √factors.2.1

def square (data : MovingData) (point : State) : ℝ := (1 - point.1.1) * (scale data point)^2

def rowJet (rows : BandRows) (value : ℝ) : Jet :=
  (fun band => rows band value, fun band => deriv (rows band) value)

def velocity (radial : ℝ) (slopes : Values) : State :=
  ((1, 0), fun band => slopes band * deriv (native splineScale) radial)

def rate (data : MovingData) (source : Source) (jet : Jet) : ℝ :=
  fderiv ℝ (square data) (source, jet.1) (velocity source.1 jet.2)

end Cartan.FoldedRadialRowModel
