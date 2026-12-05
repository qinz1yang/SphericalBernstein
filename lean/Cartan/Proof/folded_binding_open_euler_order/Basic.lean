import Cartan.Lib.FoldedContactFrameCalculus

noncomputable section

namespace Cartan.BindingOpenEuler

open FoldedContactFrameCalculus

abbrev Plane := ℝ × ℝ
abbrev Jet := Plane × ℝ × Plane
abbrev radial : Plane := axisVector 0
abbrev angular : Plane := axisVector 1

def vertical (velocity : Plane) : Jet := (0, 0, velocity)

abbrev Hess {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (field : Space → ℝ) (point : Space) := fderiv ℝ (fderiv ℝ field) point

def firstJet (field : Plane → ℝ) (site : Plane) : Jet :=
  (site, field site, fderiv ℝ field site radial, fderiv ℝ field site angular)

def slopeRow (field : Plane → ℝ) (site direction : Plane) : Plane :=
  (Hess field site direction radial, Hess field site direction angular)

def raw (points : Field (Vec 3)) (param : ℝ) (arg : Jet) : ℝ :=
  contactDensity points param arg.1.1 arg.1.2 arg.2.1 arg.2.2.1 arg.2.2.2

end Cartan.BindingOpenEuler
