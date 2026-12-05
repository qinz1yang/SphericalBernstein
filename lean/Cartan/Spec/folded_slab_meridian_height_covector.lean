import Cartan.Defs
import Cartan.Lib.FoldedSlabRay
import Cartan.Lib.FoldedContactGram
import Cartan.Lib.FoldedContactJetIntegration

namespace Cartan.Spec

/-- Given the meridian range condition, differentiating the presented height along the offset, label and time directions bounds its ambient gradient by 131/100 times the normalized center covector norm. -/
def folded_slab_meridian_height_covector : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), 0 < param → Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Ioo (1 / 4) 13 → ∀ label : ℝ, |label| ∈ Set.Ioo 0 (Real.pi / 6) → let points := Cartan.Folded.sectionSlice sectionMap; Cartan.FoldedContactGram.Frame points param logq label → (Cartan.FoldedChamberHessianFiber.dataAt points param logq label).WithinBudget → DifferentiableAt ℝ (Function.uncurry height) (logq, label) → ∀ offset : ℝ, |offset| ≤ 1 / 2 ^ 23 → ∀ rotation : Cartan.FoldedBindingDisk.Rotation, let point := Cartan.FoldedCoreSlab.ray param sectionMap logq label offset rotation; (Cartan.FoldedSlabRay.heightGradient graph point).2 ∈ Set.range (Cartan.FoldedSlabRay.meridian rotation) → Cartan.AngularCylinder.length (Cartan.FoldedSlabRay.heightGradient graph point) ≤ 131 / 100 * ‖Cartan.FoldedContactJetIntegration.slope points param height (logq, label)‖

end Cartan.Spec
