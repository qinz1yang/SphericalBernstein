import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- A compactly supported chart test on the radius-two ball has an ambient twice continuously differentiable extension. Its trace vanishes on the rest of the carrier. -/
def schauder_patch_compact_test_lift : Prop :=
  ∀ (dim amb : ℕ) (carrier : Set (Cartan.Vec amb)) (patch : Cartan.PhysicalSchauderAtlas.Patch dim amb carrier) (test : Cartan.Vec dim → ℝ), ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 → ∃ extension : Cartan.Vec amb → ℝ, ContDiff ℝ 2 extension ∧ Cartan.PhysicalSchauderVariation.LiftsTest carrier patch.chart (Cartan.PhysicalSchauderAtlas.ball dim 2) test extension

end Cartan.Spec
