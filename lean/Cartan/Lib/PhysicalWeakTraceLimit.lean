import Cartan.Lib.PhysicalHessianEnergyCore
import Cartan.Lib.ScalarElliptic.Moser.SobolevSpace.WeakDerivatives

noncomputable section

open MeasureTheory

namespace Cartan.PhysicalWeakTraceLimit

open PhysicalSchauderAtlas (ball)
open PhysicalHessianEnergyCore (BallCoefficients BallProbe ballLoad)

def ConvergesOnBall {dim : ℕ} (radius : ℝ) (sequence : ℕ → Vec dim → ℝ)
    (value : Vec dim → ℝ) (derivative : Vec dim → Vec dim) : Prop :=
  let error := fun index point =>
    (sequence index point - value point) ^ 2 + ‖gradient (sequence index) point - derivative point‖ ^ 2
  (∀ index, IntegrableOn (error index) (ball dim radius)) ∧
    Filter.Tendsto (fun index => ∫ point in ball dim radius, error index point) Filter.atTop (nhds 0)

theorem ConvergesOnBall.congr_ae {dim : ℕ} {radius : ℝ} {sequence : ℕ → Vec dim → ℝ}
    {value replacement : Vec dim → ℝ} {derivative replacementDerivative : Vec dim → Vec dim}
    (converges : ConvergesOnBall radius sequence value derivative)
    (value_eq : value =ᵐ[volume.restrict (ball dim radius)] replacement)
    (derivative_eq : derivative =ᵐ[volume.restrict (ball dim radius)] replacementDerivative) :
    ConvergesOnBall radius sequence replacement replacementDerivative := by
  have error_eq (index : ℕ) :
      (fun point => (sequence index point - value point) ^ 2 +
        ‖gradient (sequence index) point - derivative point‖ ^ 2) =ᵐ[volume.restrict (ball dim radius)]
      (fun point => (sequence index point - replacement point) ^ 2 +
        ‖gradient (sequence index) point - replacementDerivative point‖ ^ 2) := by
    filter_upwards [value_eq, derivative_eq] with point valuePoint derivativePoint
    rw [valuePoint, derivativePoint]
  refine ⟨fun index => (integrable_congr (error_eq index)).mp (converges.1 index), ?_⟩
  convert converges.2 using 1
  exact funext (fun index => (integral_congr_ae (error_eq index)).symm)

structure WeakPair {dim : ℕ} (radius : ℝ) (value : Vec dim → ℝ)
    (derivative : Vec dim → Vec dim) : Prop where
  valueMemLp : MemLp value 2 (volume.restrict (ball dim radius))
  derivativeMemLp : MemLp derivative 2 (volume.restrict (ball dim radius))
  weakGradient : DeGiorgi.HasWeakGrad derivative value (ball dim radius)

def WeakEquation {dim : ℕ} (coeff : BallCoefficients dim) (load value : Vec dim → ℝ)
    (derivative : Vec dim → Vec dim) : Prop :=
  ∀ probe, BallProbe probe →
    (∫ point in ball dim 2, inner ℝ (coeff.principal point (derivative point)) (gradient probe point) +
      coeff.potential point * value point * probe point) = ballLoad load probe

end Cartan.PhysicalWeakTraceLimit
