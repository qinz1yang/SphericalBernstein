import Cartan.Defs
import Cartan.Lib.EquatorRotationDensity
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- The equator has finite Hausdorff area. Near time zero the area of a latitude graph is the integral of its explicit Gram density over the equator. -/
def cartan_equator_latitude_area_germ : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ), Cartan.area (Cartan.Polar.equator k) < ⊤ ∧ ∀ (height : ℝ × Cartan.Vec (k + 6) → ℝ), (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), height (0, point) = 0) → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), ContDiffAt ℝ Cartan.Round.smoothOrder height (0, point)) → Filter.EventuallyEq (nhds (0 : ℝ)) (fun time => (Cartan.area (Cartan.Round.graph (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) (fun point => height (time, point)))).toReal) (fun time => Cartan.Polar.equatorIntegral k (Cartan.Polar.equatorGraphDensity k (fun point => height (time, point))))

end Cartan.Spec
