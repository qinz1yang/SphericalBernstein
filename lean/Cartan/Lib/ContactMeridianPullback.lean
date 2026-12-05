import Cartan.Lib.PlaneParametricEulerEquation

noncomputable section

open scoped Topology

namespace Cartan.ContactMeridianPullback

abbrev Tube := ℝ → ℝ → ℝ → Vec 4
abbrev Lagrangian := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

def graph (tube : Tube) (height : Field ℝ) : Field (Vec 4) := fun time label =>
  tube time label (height time label)

def tubeJet (tube : Tube) (time label angle slopeTime slopeLabel : ℝ) :
    PlaneParametricEulerEquation.Jet :=
  let vertical := deriv (tube time label) angle
  let fixed := fun radial angular => tube radial angular angle
  (tube time label angle, derivAxis 0 fixed time label + slopeTime • vertical,
    derivAxis 1 fixed time label + slopeLabel • vertical)

def graphValue (lag : Lagrangian) (height : Field ℝ) (time label : ℝ) : ℝ :=
  lag time label (height time label) (derivAxis 0 height time label) (derivAxis 1 height time label)

def eulerNumerator (lag : Lagrangian) (height : Field ℝ) (time label : ℝ) : ℝ :=
  let radial := derivAxis 0 height
  let angular := derivAxis 1 height
  let first := fun base pos => deriv (fun slope => lag base pos (height base pos) slope (angular base pos)) (radial base pos)
  let second := fun base pos => deriv (lag base pos (height base pos) (radial base pos)) (angular base pos)
  let direct := deriv (fun angle => lag time label angle (radial time label) (angular time label)) (height time label)
  derivAxis 0 first time label + derivAxis 1 second time label - direct

structure RegularAt (surface : Field (Vec 4)) (site : ℝ × ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 (Function.uncurry surface) site
  sphere : ∀ᶠ point : ℝ × ℝ in 𝓝 site, ‖surface point.1 point.2‖ = 1
  rank : LinearIndependent ℝ (fun index : Fin 2 => derivAxis index surface site.1 site.2)
  axial : 0 < surface site.1 site.2 2
  gaps : ∀ index : Fin 3, 0 < gap (surface site.1 site.2).ofLp index

end Cartan.ContactMeridianPullback
