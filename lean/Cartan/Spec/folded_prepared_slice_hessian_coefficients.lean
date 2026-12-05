import Cartan.Defs
import Cartan.Lib.FoldedChamberHessianFiber

namespace Cartan.Spec

/-- On every sufficiently fine prepared center the chamber slices are regular, their curvatures and speed jets approach the fitted ones, and their mass and normalized covector maps have arbitrarily small relative error. The smoothed shape norm, speed factor and speed gradient stay within the explicit enlarged bounds. -/
def folded_prepared_slice_hessian_coefficients : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ tolerance : ℝ, 0 < tolerance → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let reference := Cartan.angularSlice moving param; let actual := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); Cartan.FoldedChamberHessianFiber.Regular reference ∧ Cartan.FoldedChamberHessianFiber.Regular actual ∧ Cartan.FoldedChamberHessianFiber.CoefficientsClose param reference actual tolerance ∧ ∀ logq label, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → (Cartan.FoldedChamberHessianFiber.dataAt actual param logq label).WithinBudget)

end Cartan.Spec
