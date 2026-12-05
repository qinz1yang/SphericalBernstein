import Cartan.Defs
import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.FoldedChamberHessianFiber

namespace Cartan.Spec

/-- At the center of a presented regular ray the angular distance gradient is the rotated oriented slice normal, and its time component is minus the normal speed. -/
def folded_zero_ray_distance_gradient : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.FoldedChamberHessianFiber.Regular (Cartan.Folded.sectionSlice sectionMap) → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Ioo (1 / 4) 13 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ rotation : Cartan.FoldedBindingDisk.Rotation, let slice := Cartan.measureSlice (Cartan.Folded.sectionSlice sectionMap) param logq label; Cartan.AngularCylinder.grad graph.distance (Cartan.FoldedCoreSlab.ray param sectionMap logq label 0 rotation) = (-slice.speed, Cartan.CoreSlabOrbitCoordinates.lift rotation false slice.normal)

end Cartan.Spec
