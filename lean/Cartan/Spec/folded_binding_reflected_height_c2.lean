import Cartan.Defs
import Cartan.Lib.FoldedBindingContactGerms

namespace Cartan.Spec

/-- At each finite binding-end radius beyond the interface, the even meridian reflection of a closed-gate solution height is twice continuously differentiable across the repeated-eigenvalue orbit. -/
def folded_binding_reflected_height_c2 : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows) (force : Cartan.Vec (dim + 6) → ℝ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection moving rows) → Cartan.SharpContinuation.OnClosedGate dim (Cartan.Folded.roundSection moving rows) force (fun height => ∀ logq : ℝ, 11 < Real.exp logq → ContDiffAt ℝ 2 (Cartan.FoldedBindingContactGerms.reflectedHeight height) (logq, Real.pi / 6))

end Cartan.Spec
