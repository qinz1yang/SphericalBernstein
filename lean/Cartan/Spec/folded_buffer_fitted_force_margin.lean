import Cartan.Defs
import Cartan.Lib.FoldedSlabPrescribedForce

namespace Cartan.Spec

/-- On the fitted section the physical center trace times the nonaxial radius divided by the parallel Jacobian has a uniform strict margin below the force ceiling on the regular buffer. -/
def folded_buffer_fitted_force_margin : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∃ bound : ℝ, bound < 1 / 2 ^ 30 ∧ ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ angle : ℝ, |angle| ≤ 1 / 2 ^ 23 → |Cartan.FoldedSlabPrescribedForce.frozenForce dim fitted logq label angle| ≤ bound

end Cartan.Spec
