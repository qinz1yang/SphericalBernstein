import Cartan.Defs
import Cartan.Lib.FoldedBindingScalarReadout

namespace Cartan.Spec

/-- On a fixed unit axial slice, the physical scalar coordinate of an embedded solution admits a local continuously differentiable extension in the six nonaxial coordinates whose value and derivative vanish at the binding. -/
def folded_binding_flat_cap_extension : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → ∀ (rows : Cartan.Folded.BandRows) (force : Cartan.Vec (dim + 6) → ℝ) (time : ℝ) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim (Cartan.Folded.roundSection moving rows) force time map height → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∃ field : Cartan.Vec 6 → ℝ, ContDiffAt ℝ 1 field 0 ∧ field 0 = 0 ∧ fderiv ℝ field 0 = 0 ∧ ∃ width > (0 : ℝ), ∀ block : Cartan.Vec 6, ‖block‖ < width → Cartan.FoldedBindingScalarReadout.capPoint axis block ∈ Cartan.Round.inSpace (Set.range map) → field block = block (Fin.last 5)

end Cartan.Spec
