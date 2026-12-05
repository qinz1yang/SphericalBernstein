import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus
import Cartan.Lib.RoundHausdorffVariation
import Cartan.Spec.round_patch_hausdorff_area_formula
import Cartan.Spec.round_closed_surface_hausdorff_mass_pos_finite

namespace Cartan.Spec

/-- Assuming the chart area formula (and the mass child), on a closed round hypersurface the integrated surface divergence of the tangential projection x ↦ W x - <W x, x> x of a smooth Euclidean field W equals minus the integral pairing of W with the spherical mean curvature vector. -/
def round_closed_surface_projected_divergence_integral : Prop :=
  Cartan.Spec.round_closed_surface_hausdorff_mass_pos_finite → Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → ∀ field : Cartan.Round.Space (k + 6) → Cartan.Round.Space (k + 6), ContDiff ℝ Cartan.Round.smoothOrder field → (∫ point in surface, (let patch := Cartan.Round.patchAt (k + 4) (Cartan.Round.inSpace surface) point.val; ∑ row : Fin (k + 4), ∑ col : Fin (k + 4), (Cartan.Round.metric patch.chart patch.base)⁻¹ row col * inner ℝ (Cartan.Round.first ((fun position => field position - inner ℝ (field position) position • position) ∘ patch.chart) patch.base row) (Cartan.Round.first patch.chart patch.base col)) ∂(MeasureTheory.Measure.hausdorffMeasure ((k : ℝ) + 4))) = -∫ point in surface, inner ℝ (field point.val) (Cartan.Round.patchSphericalMeanVector (Cartan.Round.patchAt (k + 4) (Cartan.Round.inSpace surface) point.val)) ∂(MeasureTheory.Measure.hausdorffMeasure ((k : ℝ) + 4))

end Cartan.Spec
