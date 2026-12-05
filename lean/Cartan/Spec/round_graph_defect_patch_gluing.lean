import Cartan.Defs
import Cartan.Lib.RoundGraphDefect

namespace Cartan.Spec

/-- For all sufficiently small heights, the oriented trace minus the prescribed force has the same value in every regular patch at each foot. These values give a scalar field on the base for nearby real times. -/
def round_graph_defect_patch_gluing : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : ℝ), Cartan.Round.ClosedSurface (dim + 4) surface → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace surface) normal → ∀ collar : Cartan.SignedNormalHolderChart.Collar dim surface, ∃ values : ℝ × collar.sections 2 → Cartan.Vec (dim + 6) → ℝ, ∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), Cartan.RoundGraphDefect.HasPatchValues surface normal force pair.1 (collar.rep pair.2) (values pair)

end Cartan.Spec
