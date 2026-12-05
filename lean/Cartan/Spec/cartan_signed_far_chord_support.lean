import Cartan.Defs
import Cartan.Lib.FoldedMeridianControl

namespace Cartan.Spec

/-- The ordered matrix angle plus twice the height separates all labels of the signed closed meridian. Its Lipschitz bound in the ambient chord gives the supporting inequality at separations greater than one sixty-fourth. -/
def cartan_signed_far_chord_support : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param logq : ℝ), Cartan.FoldedMeridian.SignedSection (points logq) → (∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), Cartan.sheetBounds points param logq label 0) → let labels := Set.Icc (-(Real.pi / 6)) (Real.pi / 6); Set.InjOn (points logq) labels ∧ ∀ foot ∈ labels, ∀ other ∈ labels, 1 / 64 < |other - foot| → let chord := points logq other - points logq foot; 2 * |inner ℝ (Cartan.sliceNormal points logq foot) chord| ≤ 2560 * ‖chord‖ ^ 2

end Cartan.Spec
