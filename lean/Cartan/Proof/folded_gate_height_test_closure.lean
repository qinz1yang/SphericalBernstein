import Cartan.Spec.folded_gate_height_test_closure
import Cartan.Lib.FoldedTestClosureLimits

open Filter MeasureTheory

namespace Cartan.Proof

open SharpContinuation FoldedTestClosureMasks

theorem folded_gate_height_test_closure : Cartan.Spec.folded_gate_height_test_closure := by
  intro moving dim dimension
  dsimp only
  intro tube cylinder
  obtain ⟨paramPos, paramSmall⟩ := FoldedBracketingCoefficients.parameters dimension
  obtain ⟨cutoff, cutoffPos, prepared⟩ :=
    (FoldedBracketingCoefficients.fine dimension tube cylinder).and
      (FoldedTestClosureGeometry.prepared dimension tube)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready
  obtain ⟨geometry, wall⟩ := prepared rows force ready
  intro time timeMem sphereMap height solution jet
  constructor
  · rw [FoldedBracketingDensity.energy_eq]
    exact integral_nonneg fun radialTime => mul_nonneg (CylinderTailWeight.mass_nonneg paramPos.le radialTime)
      (FoldedBracketingDensity.slice_nonneg geometry jet radialTime)
  · intro epsilon epsilonPos
    have radialLimit := FoldedTestClosureLimits.radial_limit paramPos paramSmall geometry solution.smoothHeight jet
    obtain ⟨radialIndex, radialClose⟩ := ((tendsto_order.1 radialLimit).2 _ (sq_pos_of_pos epsilonPos)).exists
    have angularLimit := FoldedTestClosureLimits.angular_limit paramPos paramSmall geometry wall
      solution.smoothHeight jet solution.continuousHeight solution.odd radialIndex
    obtain ⟨angularIndex, close⟩ := ((tendsto_order.1 angularLimit).2 _ radialClose).exists
    exact ⟨⟨_, trunc_test solution.smoothHeight radialIndex angularIndex⟩, (Real.sqrt_lt' epsilonPos).2 close⟩

end Cartan.Proof
