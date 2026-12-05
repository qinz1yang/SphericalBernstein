import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus
import Cartan.Spec.round_patch_hausdorff_area_formula
import Cartan.Spec.round_closed_surface_hausdorff_mass_pos_finite
import Cartan.Spec.round_closed_surface_sphere_diffeomorph_image

namespace Cartan.Spec

/-- Assuming the chart area formula (and the mass and image children), the Hausdorff area of the image of a closed round hypersurface under an admissible family of sphere diffeomorphisms is differentiable at time zero, with derivative the integral of the surface divergence g^{ij}<d_i(V o X), X_j> of any smooth ambient field V equal to the initial velocity on the surface. -/
def round_ambient_flow_area_first_variation_divergence : Prop :=
  Cartan.Spec.round_closed_surface_hausdorff_mass_pos_finite → Cartan.Spec.round_closed_surface_sphere_diffeomorph_image → Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → ∀ (flow : ℝ → Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (Cartan.Sphere (k + 5)) (Cartan.Sphere (k + 5)) Cartan.Round.smoothOrder), (∀ point, flow 0 point = point) → ContMDiff ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5))))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) Cartan.Round.smoothOrder (fun pair : ℝ × Cartan.Sphere (k + 5) => flow pair.1 pair.2) → ∀ field : Cartan.Round.Space (k + 6) → Cartan.Round.Space (k + 6), ContDiff ℝ Cartan.Round.smoothOrder field → (∀ point ∈ surface, HasDerivAt (fun time : ℝ => ((flow time point).val : Cartan.Round.Space (k + 6))) (field point.val) 0) → HasDerivAt (fun time : ℝ => (Cartan.area ((flow time) '' surface)).toReal) (∫ point in surface, (let patch := Cartan.Round.patchAt (k + 4) (Cartan.Round.inSpace surface) point.val; ∑ row : Fin (k + 4), ∑ col : Fin (k + 4), (Cartan.Round.metric patch.chart patch.base)⁻¹ row col * inner ℝ (Cartan.Round.first (field ∘ patch.chart) patch.base row) (Cartan.Round.first patch.chart patch.base col)) ∂(MeasureTheory.Measure.hausdorffMeasure ((k : ℝ) + 4))) 0

end Cartan.Spec
