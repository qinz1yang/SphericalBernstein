import Cartan.Defs
import Cartan.Lib.FoldedTestMeridian

namespace Cartan.Spec

/-- An odd chamber test lifts through the given ray coordinates to a smooth motion of three-space supported in a fixed compact subset of the principal band. It translates every angle in the inner strip by the prescribed test value times the amplitude. -/
def folded_test_meridian_cutoff_translation : Prop :=
  ∀ ray : Cartan.FoldedTestMeridian.Site → Cartan.Vec 3, Set.InjOn ray Cartan.FoldedTestMeridian.closedTube → Set.MapsTo ray Cartan.FoldedTestMeridian.openTube Cartan.FoldedTestMeridian.principalBand → (∀ site : Cartan.FoldedTestMeridian.Site, site.1.2 ∈ Set.Ioo (-(Real.pi / 6)) (Real.pi / 6) → ContDiffAt ℝ Cartan.Round.smoothOrder ray site) → IsOpen (Set.image ray Cartan.FoldedTestMeridian.openTube) → ∀ read : Cartan.Vec 3 → Cartan.FoldedTestMeridian.Site, Set.LeftInvOn read ray Cartan.FoldedTestMeridian.openTube → ContDiffOn ℝ Cartan.Round.smoothOrder read (Set.image ray Cartan.FoldedTestMeridian.openTube) → ∀ test : Cartan.Folded.chamberTests, ∃ motion : ℝ × Cartan.Vec 3 → Cartan.Vec 3, ContDiff ℝ Cartan.Round.smoothOrder motion ∧ (∀ point, motion (0, point) = point) ∧ (∃ carrier : Set (Cartan.Vec 3), IsCompact carrier ∧ carrier ⊆ Cartan.FoldedTestMeridian.principalBand ∧ ∀ amp point, point ∉ carrier → motion (amp, point) = point) ∧ ∀ logq label, label ∈ Cartan.SharpContinuation.labels → ∀ angle : ℝ, |angle| ≤ 1 / 2 ^ 23 → ∀ amp : ℝ, motion (amp, ray ((logq, label), angle)) = ray ((logq, label), angle + amp * (test.val (logq, label) - test.val (logq, -label)))

end Cartan.Spec
