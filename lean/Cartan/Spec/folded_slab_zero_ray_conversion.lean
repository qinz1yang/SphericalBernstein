import Cartan.Defs
import Cartan.Lib.FoldedSlabTraceCoordinates

namespace Cartan.Spec

/-- At zero offset on each regular ray, the absolute cylinder parallel trace equals the absolute physical center trace multiplied by the physical radius and the cylinder distance gradient length. -/
def folded_slab_zero_ray_conversion : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ rotation, |Cartan.FoldedSlabTraceCoordinates.rayTrace param sectionMap graph logq label 0 rotation| = |Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param sectionMap logq label|)

end Cartan.Spec
