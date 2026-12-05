import Cartan.Defs
import Cartan.Spec.folded_chamber_zero_fiber_hessian

namespace Cartan.Spec

/-- Use the center fiber polynomial and relative coefficient control to transport both certified signed comparisons from cuts at plus and minus 1/256 to the perturbed cuts at plus and minus 255/65536. -/
def folded_chamber_signed_form_transfer : Prop :=
  Cartan.Spec.folded_chamber_zero_fiber_hessian → ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.CylinderBounds moving param → Cartan.Folded.signedIndexBounds moving param → ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ sectionMap : Cartan.Field (Cartan.Vec 4), let reference := Cartan.angularSlice moving param; let actual := Cartan.Folded.sectionSlice sectionMap; Cartan.FoldedChamberHessianFiber.Regular reference → Cartan.FoldedChamberHessianFiber.Regular actual → Cartan.FoldedChamberHessianFiber.CoefficientsClose param reference actual tolerance → Cartan.FoldedChamberHessianFiber.HasFiberDensity param actual → Cartan.Spectral.BracketsIndex 2 (fun test => Cartan.SharpContinuation.areaHessian param sectionMap 0 test - (255 / 65536) * Cartan.SharpContinuation.energySq param sectionMap (Cartan.SharpContinuation.testField test)) (fun test => Cartan.SharpContinuation.areaHessian param sectionMap 0 test + (255 / 65536) * Cartan.SharpContinuation.energySq param sectionMap (Cartan.SharpContinuation.testField test))

end Cartan.Spec
