import Cartan.Lib.FoldedFrozenJetWindow

noncomputable section

namespace Cartan.FrozenProductJetTransfer

open Folded FoldedFrozenJetWindow SharpContinuation Metric

theorem pair_control {Left Right : Type*} [NormedAddCommGroup Left] [NormedAddCommGroup Right]
    {moving : MovingData} {dim : ℕ} {radius : ℝ}
    {first : Field (Vec 4) → Coords 3 → Left} {second : Field (Vec 4) → Coords 3 → Right}
    (left : BoundedControl moving dim radius first) (right : BoundedControl moving dim radius second) :
    BoundedControl moving dim radius (fun sectionMap site => (first sectionMap site, second sectionMap site)) := by
  obtain ⟨⟨leftBound, boundLeft⟩, closeLeft⟩ := left
  obtain ⟨⟨rightBound, boundRight⟩, closeRight⟩ := right
  constructor
  · refine ⟨max leftBound rightBound, fun site inside => ?_⟩
    exact max_le_max (boundLeft site inside) (boundRight site inside)
  · intro error positive
    obtain ⟨cutoff, cutPos, both⟩ := (closeLeft error positive).and (closeRight error positive)
    refine ⟨cutoff, cutPos, fun rows force ready site inside => ?_⟩
    obtain ⟨one, two⟩ := both rows force ready
    exact max_le (one site inside) (two site inside)

theorem continuous_control {Space Value : Type*} [NormedAddCommGroup Space] [ProperSpace Space]
    [PseudoMetricSpace Value] {moving : MovingData} {dim : ℕ} {radius : ℝ}
    {field : Field (Vec 4) → Coords 3 → Space} (controlled : BoundedControl moving dim radius field)
    {output : Space → Value} (reg : Continuous output) (loss : ℝ) (positive : 0 < loss) :
    FineCenters moving dim (fun rows _ => ∀ site ∈ window radius,
      dist (output (field (roundSection moving rows) site))
        (output (field (fittedSection moving dim) site)) ≤ loss) := by
  obtain ⟨⟨bound, bounded⟩, close⟩ := controlled
  have uniform := (isCompact_closedBall (0 : Space) (bound + 1)).uniformContinuousOn_of_continuous
    reg.continuousOn
  obtain ⟨delta, deltaPos, estimate⟩ := Metric.uniformContinuousOn_iff_le.mp uniform loss positive
  obtain ⟨cutoff, cutPos, fine⟩ := close (min delta 1) (lt_min deltaPos zero_lt_one)
  refine ⟨cutoff, cutPos, fun rows force ready site inside => ?_⟩
  have near : dist (field (roundSection moving rows) site) (field (fittedSection moving dim) site) ≤
      min delta 1 := by simpa only [dist_eq_norm] using fine rows force ready site inside
  have fitBound := bounded site inside
  apply estimate
  · rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_const_of_dist_le (near.trans (min_le_right ..))).trans
      (add_le_add fitBound (le_refl 1))
  · rw [mem_closedBall, dist_zero_right]
    linarith
  · exact near.trans (min_le_left ..)

end Cartan.FrozenProductJetTransfer
