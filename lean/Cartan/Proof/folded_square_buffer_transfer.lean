import Cartan.Spec.folded_square_buffer_transfer
import Cartan.Proof.folded_square_buffer_transfer.Chord
import Cartan.Proof.folded_square_buffer_transfer.Gap

namespace Cartan.Proof

open Set FoldedSquareTube FoldedCenterPreparation FoldedSquareBufferTransfer

theorem folded_square_buffer_transfer : Cartan.Spec.folded_square_buffer_transfer := by
  intro reference chord gap chordPos gapPos chords gaps
  let tolerance := min (chord / 2) (gap / 8)
  have tolPos : 0 < tolerance := lt_min (by positivity) (by positivity)
  refine ⟨tolerance, tolPos, ?_⟩
  intro sectionMap radial close
  let points := sliceAtSquare sectionMap
  let lower := min (chord / 2) (gap / 2)
  have chordBound : ChordLower points (chord / 2) := transferChord (min_le_left _ _) chords close
  have allowance : lower + 4 * tolerance ≤ gap := by
    linarith only [show lower ≤ gap / 2 from min_le_right _ _, show tolerance ≤ gap / 8 from min_le_right _ _]
  have gapBound : GapLower points lower := transferGap tolPos.le allowance gaps close
  refine ⟨radial, ?_, lower, lt_min (by positivity) (by positivity), ?_⟩
  · intro square inSquares first inFirst second inSecond same
    by_contra distinct
    have bound := chordBound square inSquares first inFirst second inSecond
    change strip points square first = strip points square second at same
    rw [same, dist_self] at bound
    exact (not_lt_of_ge bound) (mul_pos (half_pos chordPos) (dist_pos.mpr distinct))
  · intro square inSquares label inLabels height heightBound
    have inRectangle : (label, height) ∈ rectangle := ⟨inLabels, abs_le.mp heightBound⟩
    exact ⟨(min_le_left _ _).trans (labelDerivative_lower chordBound inSquares inLabels inRectangle.2
      (close.differentiable square inSquares (label, height) inRectangle)),
      gapBound square inSquares (label, height) inRectangle⟩

end Cartan.Proof
