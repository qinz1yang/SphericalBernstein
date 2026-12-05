import Cartan.Defs
import Cartan.Spec.folded_chamber_scaled_fiber_budget

namespace Cartan.Spec

/-- Integrate the fiber estimate against induced mass for smooth chamber heights and compactly supported tests, retaining the segment scale and the stipulated center energy. -/
def folded_chamber_fiber_budget_integration : Prop :=
  Cartan.Spec.folded_chamber_scaled_fiber_budget → ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)), 0 < param → let actual := Cartan.Folded.sectionSlice sectionMap; Cartan.FoldedChamberHessianFiber.Regular actual → Cartan.FoldedChamberHessianFiber.HasFiberDensity param actual → (∀ logq label, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → (Cartan.FoldedChamberHessianFiber.dataAt actual param logq label).WithinBudget) → ∀ height, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ scale ∈ Set.Icc (0 : ℝ) 1, ∀ test, |Cartan.SharpContinuation.areaHessian param sectionMap (fun logq label => scale * height logq label) test - Cartan.SharpContinuation.areaHessian param sectionMap 0 test| ≤ scale * (791 / 2 ^ 23 + 351 / 120000) * Cartan.SharpContinuation.energySq param sectionMap (Cartan.SharpContinuation.testField test)

end Cartan.Spec
