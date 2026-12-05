import Cartan.Defs
import Cartan.Lib.FoldedMeridianControl

namespace Cartan.Spec

/-- For a signed unit meridian with the positive-half length and shape bounds, integrating the unit tangent controls the normal component of every chord of label separation at most one sixty-fourth. This includes chords crossing the seam and chords based at a wall. -/
def cartan_signed_short_chord_support : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param logq : ℝ), Cartan.FoldedMeridian.SignedSection (points logq) → (∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), let slice := Cartan.measureSlice points param logq label; 1 / 12 ≤ slice.length ∧ slice.length ≤ 8 ∧ (∑ index, slice.curv index ^ 2) < 25) → let labels := Set.Icc (-(Real.pi / 6)) (Real.pi / 6); ∀ foot ∈ labels, ∀ other ∈ labels, |other - foot| ≤ 1 / 64 → let chord := points logq other - points logq foot; 2 * |inner ℝ (Cartan.sliceNormal points logq foot) chord| ≤ 2560 * ‖chord‖ ^ 2

end Cartan.Spec
