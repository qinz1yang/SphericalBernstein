import Cartan.Defs
import Cartan.Lib.FoldedTubeVolumeJets

namespace Cartan.Spec

/-- A positive tolerance depending only on the Jacobian derivative bound and requested loss suffices for division by a Jacobian of at least one half. The value and inverse-Gram length of the resulting first jet increase by at most the loss. -/
def folded_tube_quotient_estimate : Prop :=
  ∀ bound loss : ℝ, 0 ≤ bound → 0 < loss → ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ (points : Cartan.Field (Cartan.Vec 3)) (param : ℝ) (coord : Cartan.Coords 6), let length := Cartan.FoldedTubeVolumeJets.jetLength points param coord; ∀ (jac err frozen sampled : ℝ) (jacJet errJet frozenJet sampledJet : Cartan.Coords 6), 1 / 2 ≤ jac → length jacJet ≤ bound → |err| < tolerance → Cartan.quadratic (Cartan.tubeMetric points param coord)⁻¹ errJet < tolerance ^ 2 → err = jac * (sampled - frozen) → errJet = jac • (sampledJet - frozenJet) + (sampled - frozen) • jacJet → |sampled| ≤ |frozen| + loss ∧ length sampledJet ≤ length frozenJet + loss

end Cartan.Spec
