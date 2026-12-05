import Cartan.Defs
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- At a connected regular limit, smooth subsequence upgrade represents every sufficiently near gate image using a prescribed unit normal and ambient offsets small to any fixed finite order. -/
def folded_upgrade_fixed_normal_jets : Prop :=
  ∀ (dim : ℕ) (gate : Set (unitInterval × Cartan.FoldedGateImages.Surface dim)), Cartan.FoldedGateImages.SmoothUpgrade dim gate → ∀ (point : gate) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), let surface := (point.val.2 : Set (Cartan.Sphere (dim + 5))); Cartan.Round.ClosedSurface (dim + 4) surface → IsConnected surface → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace surface) normal → ∀ (order : ℕ) (radius : ℝ), 0 < radius → ∀ᶠ other : gate in nhds point, ∃ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset ∧ Cartan.FoldedGateNormalChart.SmallJet dim surface order radius offset ∧ (other.val.2 : Set _) = Cartan.Round.graph surface normal offset

end Cartan.Spec
