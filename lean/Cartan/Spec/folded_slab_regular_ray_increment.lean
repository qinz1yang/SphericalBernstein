import Cartan.Defs
import Cartan.Lib.FoldedSlabTraceCoordinates

namespace Cartan.Spec

/-- The change of the presented parallel trace from the foot of any regular ray equals the signed offset times the explicit meridian tube coefficient. -/
def folded_slab_regular_ray_increment : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ offset : ℝ, |offset| ≤ 1 / 2 ^ 23 → ∀ rotation, Cartan.FoldedSlabTraceCoordinates.rayTrace param sectionMap graph logq label offset rotation = Cartan.FoldedSlabTraceCoordinates.rayTrace param sectionMap graph logq label 0 rotation + offset * Cartan.tubeLevel (Cartan.Folded.sectionSlice sectionMap) param ![logq, label, offset, 0, 0, 0])

end Cartan.Spec
