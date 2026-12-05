import Cartan.Defs
import Cartan.Lib.BindingPolarChamber

namespace Cartan.Spec

/-- Choose a smaller radius uniformly in height. On the closed signed diagonal sector the three-component meridian displacement from the flat sector is one-half Lipschitz in Euclidean chord distance. -/
def binding_polar_signed_meridian_chords : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ polar : Cartan.FoldedBindingCollar.PolarFrame param sectionMap, ∀ outer > (0 : ℝ), ∃ width : ℝ, 0 < width ∧ width < 1 / 4 ∧ width < polar.width ∧ width < outer ∧ ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.univ ×ˢ Cartan.SharpContinuation.labels) → Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → Cartan.BindingPolarChamber.LogLabelBound param outer (1 / 1000) height → Cartan.BindingPolarChamber.DisplacementChords width (1 / 2) (Cartan.BindingPolarChamber.meridian param sectionMap height)

end Cartan.Spec
