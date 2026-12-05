import Cartan.Spec.folded_compact_regular_orbit_curvature_jets
import Cartan.Lib.FoldedCompactSliceCurvatureBounds

namespace Cartan.Proof

theorem folded_compact_regular_orbit_curvature_jets : Cartan.Spec.folded_compact_regular_orbit_curvature_jets := by
  intro moving dim _ param tube radius _
  obtain ⟨bound, nonneg, cutoff, positive, jets⟩ := FoldedCompactSliceCurvatureBounds.fine_first_jets tube radius
  exact ⟨bound, nonneg, cutoff, positive, fun rows force ready site member index _ =>
    jets rows force ready site member index.succ⟩

end Cartan.Proof
