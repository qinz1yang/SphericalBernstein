import Cartan.Defs
import Cartan.Lib.FoldedSlabTraceCoordinates

namespace Cartan.Spec

/-- A common absolute trace bound for the two opposite offsets on the positive regular half chamber extends to every rotated ray of the closed signed chamber at the given offset. -/
def folded_slab_signed_ray_closure : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ offset bound : ℝ, |offset| ≤ 1 / 2 ^ 23 → (∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ amplitude : ℝ, |amplitude| = |offset| → ∀ rotation, |Cartan.FoldedSlabTraceCoordinates.rayTrace param sectionMap graph logq label amplitude rotation| ≤ bound) → ∀ label ∈ Cartan.SharpContinuation.labels, ∀ rotation, |Cartan.FoldedSlabTraceCoordinates.rayTrace param sectionMap graph logq label offset rotation| ≤ bound)

end Cartan.Spec
