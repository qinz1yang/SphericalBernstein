import Cartan.Defs
import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.FoldedChamberHessianFiber
import Cartan.Lib.FoldedZeroRayCalculus

namespace Cartan.Spec

/-- Given the distance gradient at the foot, tracing on the four angular tangents and the remaining unit time tangent gives the sum of the angular curvatures, the transported speed derivative divided by one plus speed squared, and drift times speed. -/
def folded_zero_ray_tangent_trace : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.FoldedChamberHessianFiber.Regular (Cartan.Folded.sectionSlice sectionMap) → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Ioo (1 / 4) 13 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ rotation : Cartan.FoldedBindingDisk.Rotation, let points := Cartan.Folded.sectionSlice sectionMap; let slice := Cartan.measureSlice points param logq label; Cartan.AngularCylinder.grad graph.distance (Cartan.FoldedCoreSlab.ray param sectionMap logq label 0 rotation) = (-slice.speed, Cartan.CoreSlabOrbitCoordinates.lift rotation false slice.normal) → Cartan.FoldedSlabTraceCoordinates.rayTrace param sectionMap graph logq label 0 rotation = Cartan.FoldedZeroRayCalculus.traceJet points param logq label

end Cartan.Spec
