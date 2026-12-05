import Cartan.Defs
import Cartan.Lib.FoldedSlabRay

namespace Cartan.Spec

/-- A closed bound on the length of the extended height gradient along a continuous curve in the tube passes from the two open half chambers to every closed label. -/
def folded_slab_fixed_offset_closure : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (curve : ℝ → Cartan.AngularCylinder.Point size) (bound : ℝ), ContinuousOn curve Cartan.SharpContinuation.labels → (∀ label ∈ Cartan.SharpContinuation.labels, curve label ∈ graph.tube) → (∀ label : ℝ, |label| ∈ Set.Ioo 0 (Real.pi / 6) → Cartan.AngularCylinder.length (Cartan.FoldedSlabRay.heightGradient graph (curve label)) ≤ bound) → ∀ label ∈ Cartan.SharpContinuation.labels, Cartan.AngularCylinder.length (Cartan.FoldedSlabRay.heightGradient graph (curve label)) ≤ bound

end Cartan.Spec
