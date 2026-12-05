import Cartan.Lib.FoldedBindingBarrierComparison

noncomputable section

namespace Cartan.FoldedBindingTrialFlux

def trial (amp : ℝ) : Field ℝ := fun _ angle => amp * FoldedBindingBarrierComparison.shape angle

def change (points : Field (Vec 3)) (param time label amp : ℝ) : ℝ :=
  contactTrace points param (trial amp) time label - contactTrace points param (fun _ _ => 0) time label

def mass (points : Field (Vec 3)) (time label : ℝ) : ℝ :=
  ‖derivAxis 1 points time label‖ * ∏ index : Fin 3, sliceGap (points time label) index

def numerator (points : Field (Vec 3)) (param time label amp : ℝ) : ℝ :=
  let height := trial amp
  let lag := contactDensity points param
  let slopeX := derivAxis 0 height
  let slopeZ := derivAxis 1 height
  let radial := fun xx zz => deriv (fun vel => lag xx zz (height xx zz) vel (slopeZ xx zz)) (slopeX xx zz)
  let angular := fun xx zz => deriv (lag xx zz (height xx zz) (slopeX xx zz)) (slopeZ xx zz)
  let direct := deriv (fun value => lag time label value (slopeX time label) (slopeZ time label)) (height time label)
  derivAxis 0 radial time label + derivAxis 1 angular time label - direct

def secant (points : Field (Vec 3)) (param time label amp : ℝ) : ℝ :=
  (numerator points param time label amp - numerator points param time label 0) /
    ((timeWeight param time / timeRate param time) * amp)

def FourJetsClose (reference actual : Field (Vec 3)) (roof tolerance : ℝ) : Prop :=
  ∀ time ∈ Set.Icc (Real.log 11) roof, ∀ label ∈ Set.Icc (0 : ℝ) (Real.pi / 6),
    let site := (time, label)
    ContDiffAt ℝ 4 (Function.uncurry reference) site ∧ ContDiffAt ℝ 4 (Function.uncurry actual) site ∧
      ∀ order : ℕ, order ≤ 4 → ‖iteratedFDeriv ℝ order (Function.uncurry actual) site -
        iteratedFDeriv ℝ order (Function.uncurry reference) site‖ ≤ tolerance

end Cartan.FoldedBindingTrialFlux
