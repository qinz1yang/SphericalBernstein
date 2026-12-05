import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- For a smooth force the derivative bound controls the change of the volume error from zero to either sign of the gated height by the slice speed factor times the height magnitude divided by 65536. -/
def folded_volume_error_height_segment : Prop :=
  ∀ (dim : ℕ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (force : Cartan.Vec (dim + 6) → ℝ), ContDiff ℝ Cartan.Round.smoothOrder force → Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∀ logq label, label ∈ Set.Ioo 0 (Real.pi / 6) → let param := Cartan.SharpContinuation.parameter dim; let error := fun amp : ℝ => Cartan.Folded.volumeError param sectionMap force axis ![logq, label, amp, 0, 0, 0]; ∀ amp : ℝ, |amp| ≤ 1 / 2 ^ 23 → |error amp - error 0| ≤ Real.sqrt (1 + (Cartan.measureSlice (Cartan.Folded.sectionSlice sectionMap) param logq label).speed ^ 2) / 65536 * |amp|

end Cartan.Spec
