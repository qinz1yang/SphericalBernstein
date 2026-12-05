import Cartan.Defs
import Cartan.Lib.OffBindingGraphBoxes

namespace Cartan.Spec

/-- A sphere box admits one smooth ambient coordinate reader and one open window containing its full central closed height interval. This window presents every bounded graph satisfying GraphOn in that box. -/
def sphere_box_common_window : Prop :=
  ∀ (dim : ℕ) (box : Cartan.OffBindingGraphBoxes.SphereBox dim), ∃ window : Cartan.FoldedGateSheetLimits.Window dim, (∀ amplitude : ℝ, |amplitude| ≤ 1 → box.place (0, amplitude) ∈ window.region) ∧ ∀ (surface : Cartan.FoldedGateImages.Surface dim) (height : Cartan.Vec (dim + 4) → ℝ) (slopeBound : ℝ), box.GraphOn surface height slopeBound → window.Presents surface (box.sheet height)

end Cartan.Spec
