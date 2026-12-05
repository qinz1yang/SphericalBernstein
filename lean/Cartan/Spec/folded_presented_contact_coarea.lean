import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedContactEulerTesting
import Cartan.Lib.FoldedAngularSpliceAssembly

namespace Cartan.Spec

/-- Dividing the graph area density by the length of the defining gradient gives the tube volume density. Relative to the center reference this equals the product of the four parallel stretches. -/
def folded_presented_contact_coarea : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → let points := Cartan.Folded.sectionSlice sectionMap; (∀ time label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ContDiffAt ℝ 3 (Function.uncurry points) (time, label) ∧ ‖points time label‖ = 1) → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Ioo (1 / 4) 13 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), |height logq label| < 1 / 2 ^ 22 → let angle := height logq label; let point := Cartan.FoldedCoreSlab.ray param sectionMap logq label angle 1; let density := Cartan.contactDensity points param logq label angle (Cartan.derivAxis 0 height logq label) (Cartan.derivAxis 1 height logq label); let reference := Cartan.FoldedContactEulerTesting.reference points param (logq, label); density / (reference * Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.defining point)) = Cartan.FoldedAngularSpliceAssembly.ratio param sectionMap logq label angle

end Cartan.Spec
