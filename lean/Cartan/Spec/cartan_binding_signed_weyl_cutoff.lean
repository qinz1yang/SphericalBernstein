import Cartan.Defs
import Cartan.Lib.BindingDiagonalTrace

namespace Cartan.Spec

/-- A smooth odd Weyl-invariant scalar on a diagonal disk extends on a smaller disk to a signed ambient force, uniformly for all axial and height coordinates and all unit axial directions. -/
def cartan_binding_signed_weyl_cutoff : Prop :=
  ∀ (dim : ℕ), 1 ≤ dim → ∀ radius > (0 : ℝ), ∀ field : Cartan.Vec 2 → ℝ, Cartan.BindingDiagonalTrace.SignedScalar radius field → ∃ core : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim core ∧ ∃ width > (0 : ℝ), ∀ (axis : Cartan.Vec dim), ‖axis‖ = 1 → ∀ sample : Cartan.Vec 4, ‖Cartan.BindingDiagonalTrace.planePart sample‖ < width → core (Cartan.Folded.meridianPoint axis sample) = field (Cartan.BindingDiagonalTrace.planePart sample)

end Cartan.Spec
