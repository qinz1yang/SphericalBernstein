import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- For a linear map with the axial stretch inner product, differentiating its normalized spherical chart gives a scaled rank-one update of the source metric by the height derivatives. -/
def axial_normalized_patch_metric : Prop :=
  ∀ (targetDim : ℕ) (scale : ℝ), 0 < scale → scale ≤ 1 → ∀ stretch : Cartan.Round.Space 7 →L[ℝ] Cartan.Round.Space targetDim, (∀ left right : Cartan.Round.Space 7, inner ℝ (stretch left) (stretch right) = inner ℝ left right + (scale⁻¹ - 1) * Cartan.Round.axial left * Cartan.Round.axial right) → ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7) (patch : Cartan.Round.Patch 5 7), patch.At (Cartan.Round.inSpace surface) point → let length := Cartan.Axial.dilationLength scale (Cartan.Round.axial point); let slope := fun index : Fin 5 => Cartan.Round.axial (Cartan.Round.first patch.chart patch.base index); Cartan.Round.metric (fun base => (Cartan.Axial.dilationLength scale (Cartan.Round.axial (patch.chart base)))⁻¹ • stretch (patch.chart base)) patch.base = fun row col => (length ^ 2)⁻¹ * (Cartan.Round.metric patch.chart patch.base row col + ((scale⁻¹ - 1) / length ^ 2) * slope row * slope col)

end Cartan.Spec
