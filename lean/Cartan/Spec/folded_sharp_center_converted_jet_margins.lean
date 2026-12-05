import Cartan.Defs
import Cartan.Lib.FoldedSharpCenterForceCoordinates

namespace Cartan.Spec

/-- Every profile equal to the converted fitted force on the open half chamber has uniform strict value and slope margins. The inverse metric in the slope is evaluated at the chosen offset. -/
def folded_sharp_center_converted_jet_margins : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ profile : Cartan.Field ℝ, (∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → profile logq label = Cartan.FoldedSharpCenterForceCoordinates.convertedValue moving param logq label) → let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∃ valueBound slopeBound : ℝ, valueBound < 1 / 2 ^ 30 ∧ slopeBound < 1 / 128 ∧ ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 → |profile logq label| ≤ valueBound ∧ Cartan.FoldedSharpCenterForceCoordinates.chartSlope param fitted profile logq label offset ≤ slopeBound

end Cartan.Spec
