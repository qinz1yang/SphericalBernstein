import Cartan.Defs
import Cartan.Lib.FoldedTestMeridian
import Cartan.Lib.PhysicalGraphPlacement

namespace Cartan.Spec

/-- A smooth meridian motion with compact support in the principal band lifts to the symmetric matrix and scalar blocks, preserving the axial block. On the unit sphere its support is compact in the regular band, and every ordered presentation transforms in its original frame. -/
def folded_principal_meridian_motion_lift : Prop :=
  ∀ (dim : ℕ) (motion : ℝ × Cartan.Vec 3 → Cartan.Vec 3), ContDiff ℝ Cartan.Round.smoothOrder motion → (∀ point, motion (0, point) = point) → ∀ carrier : Set (Cartan.Vec 3), IsCompact carrier → carrier ⊆ Cartan.FoldedTestMeridian.principalBand → (∀ amp point, point ∉ carrier → motion (amp, point) = point) → ∃ family : ℝ × Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), ContDiff ℝ Cartan.Round.smoothOrder family ∧ (∀ point, family (0, point) = point) ∧ (∃ support : Set (Cartan.Vec (dim + 6)), IsCompact support ∧ support ⊆ Cartan.Polar.regularBand dim ∧ ∀ amp point, ‖point‖ = 1 → point ∉ support → family (amp, point) = point) ∧ ∀ (amp axial : ℝ) (ray : Cartan.Vec 3), (∀ index, 0 ≤ Cartan.sliceGap ray index) → ∀ (axis : Cartan.Vec dim) (unit : ‖axis‖ = 1) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ), family (amp, Cartan.PhysicalGraphPlacement.place rotation axis unit (Cartan.FoldedTestMeridian.assemble axial ray)) = Cartan.PhysicalGraphPlacement.place rotation axis unit (Cartan.FoldedTestMeridian.assemble axial (motion (amp, ray)))

end Cartan.Spec
