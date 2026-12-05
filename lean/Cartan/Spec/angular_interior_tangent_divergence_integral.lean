import Cartan.Defs
import Cartan.Lib.AxialAngularFlux

namespace Cartan.Spec

/-- The surface divergence of a smooth tangent field supported in the upper interior of a compact reflected surface is integrable and has integral zero for the restricted Hausdorff area. -/
def angular_interior_tangent_divergence_integral : Prop :=
  ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → ∀ field : Cartan.Round.Space 7 → Cartan.Round.Space 7, Cartan.Round.SmoothAlong 5 (Cartan.Round.inSpace surface) field → (∀ point ∈ Cartan.Round.inSpace surface, inner ℝ (field point) point = 0 ∧ inner ℝ (field point) (normal point) = 0) → (∀ point ∈ surface, point.val ∈ closure (Function.support field ∩ Cartan.Round.inSpace surface) → point ∈ Cartan.Axial.interior surface) → MeasureTheory.Integrable (Cartan.AngularResidual.surfaceTrace surface field) (Cartan.Axial.interiorAreaMeasure surface) ∧ MeasureTheory.integral (Cartan.Axial.interiorAreaMeasure surface) (Cartan.AngularResidual.surfaceTrace surface field) = 0

end Cartan.Spec
