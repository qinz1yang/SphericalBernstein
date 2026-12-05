import Cartan.Defs
import Cartan.Lib.MeridianAngularCube

namespace Cartan.Spec

/-- Let a Euclidean chart be continuously differentiable at every parameter over the open chamber and closed angular cube, and injective with full rank on the open product. If its open-product Jacobian is a continuous angular weight times an integrable chamber density, the real Hausdorff mass of the closed-angular image is the normalized angular integral times the chamber integral. -/
def separated_chamber_cube_hausdorff : Prop :=
  ∀ (dim amb : ℕ) (chart : Cartan.Vec (dim + 5) → Cartan.Vec amb) (density : Cartan.Field ℝ) (weight : Cartan.Vec (dim + 3) → ℝ), (∀ param ∈ Cartan.MeridianAngularCube.closedDomain dim, ContDiffAt ℝ 1 chart param) → Set.InjOn chart (Cartan.MeridianAngularCube.openDomain dim) → (∀ param ∈ Cartan.MeridianAngularCube.openDomain dim, let site := Cartan.MeridianAngularCube.site dim param; Function.Injective (fderiv ℝ chart param) ∧ (fderiv ℝ chart param).normDet = weight (Cartan.MeridianAngularCube.angular dim param) * density site.1 site.2) → Continuous weight → MeasureTheory.IntegrableOn (Function.uncurry density) Cartan.PhysicalChamberForms.chamber → ((MeasureTheory.Measure.hausdorffMeasure ((dim + 5 : ℕ) : ℝ)) (chart '' (Cartan.MeridianAngularCube.closedDomain dim))).toReal = Cartan.MeridianAngularCube.factor dim weight * Cartan.chamberIntegral density

end Cartan.Spec
