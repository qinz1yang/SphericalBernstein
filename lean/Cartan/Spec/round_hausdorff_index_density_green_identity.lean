import Cartan.Defs
import Cartan.Lib.RoundGramVariation
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- Green's identity with the reference Hausdorff density identifies the integrated Dirichlet energy minus the spherical curvature potential with the negative Jacobi pairing for any smooth speed. -/
def round_hausdorff_index_density_green_identity : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → Cartan.area surface < ⊤ → ∀ (normal : Cartan.Round.Space (k + 6) → Cartan.Round.Space (k + 6)) (speed : Cartan.Round.Space (k + 6) → ℝ), Cartan.Round.UnitNormal (k + 4) (Cartan.Round.inSpace surface) normal → Cartan.Round.SmoothAlong (k + 4) (Cartan.Round.inSpace surface) speed → MeasureTheory.integral ((MeasureTheory.Measure.hausdorffMeasure ((k : ℝ) + 4)).restrict surface) (fun point => let patch := Cartan.Round.patchAt (k + 4) (Cartan.Round.inSpace surface) point.val; Cartan.RoundGramVariation.indexDensity (Cartan.Round.metric patch.chart patch.base) (Cartan.Round.shape patch.chart patch.base (normal point.val)) (speed point.val) (Cartan.Round.first (speed ∘ patch.chart) patch.base)) = Cartan.Round.jacobiVariation surface normal speed

end Cartan.Spec
