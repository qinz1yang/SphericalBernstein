import Cartan.Defs
import Cartan.Lib.FoldedBindingScalarReadout

namespace Cartan.Spec

/-- Every sufficiently far carrier point on either sheet lifts to a physical graph sample with the specified axial direction and nonaxial norm smaller than any prescribed width. -/
def folded_binding_carrier_cap_samples : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation (Cartan.SharpContinuation.parameter dim) (Cartan.Folded.roundSection moving rows) height graph → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∀ width > (0 : ℝ), ∃ start : ℝ, ∀ point ∈ graph.carrier, start ≤ |point.1| → let block := Cartan.Cylinder.warp point.1 • point.2; ‖block‖ < width ∧ Cartan.FoldedBindingScalarReadout.capPoint axis block ∈ Cartan.Round.inSpace (Cartan.SharpContinuation.graphRange dim (Cartan.Folded.roundSection moving rows) height))

end Cartan.Spec
