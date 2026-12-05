import Cartan.Lib.FoldedBindingBarrierComparison
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

namespace Cartan.FoldedBindingContactGerms

abbrev wall : ℝ := Real.pi / 6

def divideWall (field : ℝ → ℝ) (label : ℝ) : ℝ :=
  if label = wall then -deriv field wall else field label / (wall - label)

def dividedDensity (points : Field (Vec 3)) (param : ℝ)
    (jet : (ℝ × ℝ) × ℝ × (ℝ × ℝ)) : ℝ :=
  divideWall (fun label => contactDensity points param jet.1.1 label jet.2.1
    jet.2.2.1 jet.2.2.2) jet.1.2

def dividedMass (points : Field (Vec 3)) (param : ℝ) (site : ℝ × ℝ) : ℝ :=
  divideWall (fun label => timeWeight param site.1 / timeRate param site.1 *
    ‖derivAxis 1 points site.1 label‖ * ∏ index : Fin 3, sliceGap (points site.1 label) index) site.2

def RegularAt (points : Field (Vec 3)) (param logq label value : ℝ) : Prop :=
  (∀ slope : ℝ × ℝ, ContDiffAt ℝ 2 (dividedDensity points param) ((logq, label), value, slope)) ∧
    ContinuousAt (dividedMass points param) (logq, label) ∧ 0 < dividedMass points param (logq, label)

def NonnegativeSlopeHessianAt (points : Field (Vec 3)) (param logq label value : ℝ) : Prop :=
  ∀ slope velocity : ℝ × ℝ, 0 ≤ deriv (deriv (fun step : ℝ =>
    dividedDensity points param ((logq, label), value, slope + step • velocity))) 0

def reflectedHeight (height : Field ℝ) (site : ℝ × ℝ) : ℝ :=
  height site.1 (wall - |site.2 - wall|)

def signedTraceGap (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ)
    (sign amp logq label : ℝ) : ℝ :=
  sign * (contactTrace points param height logq label - contactTrace points param
    (fun _ angle => (sign * amp) * FoldedBindingBarrierComparison.shape angle) logq label)

end Cartan.FoldedBindingContactGerms
