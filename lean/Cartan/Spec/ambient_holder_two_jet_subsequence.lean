import Cartan.Defs
import Cartan.Lib.PhysicalDistanceJetFields
import Cartan.Lib.EllipticInteriorRegularity

namespace Cartan.Spec

/-- A uniformly bounded sequence of Euclidean scalar heights with uniformly Hölder second derivatives has a subsequence whose first jets converge uniformly on compact sets to the first jet of a globally twice continuously differentiable height. -/
def ambient_holder_two_jet_subsequence : Prop :=
  ∀ (dim : ℕ) (exponent bound : ℝ), 0 < exponent → exponent ≤ 1 → 0 ≤ bound → ∀ (heights : ℕ → Cartan.Vec dim → ℝ) (regular : ∀ index, ContDiff ℝ 2 (heights index)), (∀ index, Cartan.EllipticRegularity.HolderJetBound Set.univ 2 exponent bound (heights index)) → ∃ (subseq : ℕ → ℕ) (height : Cartan.Vec dim → ℝ) (limitRegular : ContDiff ℝ 2 height), StrictMono subseq ∧ Filter.Tendsto (fun index => Cartan.PhysicalDistanceJetFields.ofHeight (heights (subseq index)) (regular (subseq index))) Filter.atTop (nhds (Cartan.PhysicalDistanceJetFields.ofHeight height limitRegular))

end Cartan.Spec
