import Cartan.Defs
import Cartan.Lib.EquatorNormalVariation

namespace Cartan.Spec

/-- The scalar equator is Borel in the ambient sphere and has finite Hausdorff area in its own dimension. -/
def cartan_equator_borel_finite_area : Prop :=
  ∀ (k : ℕ), MeasurableSet (Cartan.Polar.equator k) ∧ Cartan.area (Cartan.Polar.equator k) < ⊤

end Cartan.Spec
