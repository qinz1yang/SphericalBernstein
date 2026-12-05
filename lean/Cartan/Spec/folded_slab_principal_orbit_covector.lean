import Cartan.Defs
import Cartan.Lib.FoldedSlabRay

namespace Cartan.Spec

/-- At a ray sample with distinct eigenvalues, the angular gradient of distance minus defining lies in the rotated diagonal meridian. Its derivatives on the three rotation directions vanish. -/
def folded_slab_principal_orbit_covector : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Ioo (1 / 4) 13 → ∀ label ∈ Cartan.SharpContinuation.labels, ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 → (∀ index : Fin 3, Cartan.sliceGap (Cartan.parallelSlice (Cartan.Folded.sectionSlice sectionMap) logq label offset) index ≠ 0) → ∀ rotation : Cartan.FoldedBindingDisk.Rotation, let point := Cartan.FoldedCoreSlab.ray param sectionMap logq label offset rotation; (Cartan.FoldedSlabRay.heightGradient graph point).2 ∈ Set.range (Cartan.FoldedSlabRay.meridian rotation)

end Cartan.Spec
