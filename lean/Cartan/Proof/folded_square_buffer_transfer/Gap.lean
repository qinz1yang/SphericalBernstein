import Cartan.Lib.FoldedSquareSourceGapBounds

namespace Cartan.Proof.FoldedSquareBufferTransfer

open Set FoldedSquareTube FoldedSquareSourceGapBounds

theorem transferGap {reference points : Field (Vec 3)} {gap tolerance lower : ℝ}
    (nonneg : 0 ≤ tolerance) (small : lower + 4 * tolerance ≤ gap)
    (fittedBound : GapLower reference gap) (close : StripPerturbation reference points tolerance) :
    GapLower points lower := by
  rintro square inSquares ⟨label, height⟩ inRectangle index
  let error := fun pair => strip points square pair - strip reference square pair
  have estimate : 0 ≤ sourceGap label index ∧
      |sliceGap (error (label, height)) index| ≤ 4 * tolerance * sourceGap label index := by
    rcases sourceGap_control inRectangle.1 index with large | ⟨wall, inWall, vanishes, wallDistance⟩
    · have valueBound : ‖error (label, height)‖ ≤ tolerance :=
        close.value square inSquares (label, height) inRectangle
      have scaled := mul_le_mul_of_nonneg_left large (show 0 ≤ 4 * tolerance by positivity)
      exact ⟨by linarith, by linarith [abs_sliceGap_le (error (label, height)) index]⟩
    · have onWall : (wall, height) ∈ rectangle := ⟨inWall, inRectangle.2⟩
      have zeroError : sliceGap (error (wall, height)) index = 0 := by
        dsimp only [error]
        rw [sliceGap_sub, close.wall square inSquares (wall, height) onWall index vanishes, sub_self]
      have increments : ‖error (label, height) - error (wall, height)‖ ≤ tolerance * dist label wall := by
        rw [← dist_eq_norm]
        simpa only [dist_prod_same_right] using
          close.increments square inSquares (label, height) inRectangle (wall, height) onWall
      have linearBound := abs_sliceGap_le (error (label, height) - error (wall, height)) index
      rw [sliceGap_sub, zeroError, sub_zero] at linearBound
      have gapNonneg := dist_nonneg.trans wallDistance
      refine ⟨gapNonneg, ?_⟩
      linarith only [linearBound, increments, mul_le_mul_of_nonneg_left wallDistance nonneg,
        mul_nonneg nonneg gapNonneg]
  obtain ⟨gapNonneg, errorBound⟩ := estimate
  have difference : sliceGap (error (label, height)) index = sliceGap (strip points square (label, height)) index -
      sliceGap (strip reference square (label, height)) index := sliceGap_sub _ _ _
  rw [difference] at errorBound
  have base := fittedBound square inSquares (label, height) inRectangle index
  linarith only [(abs_le.mp errorBound).1, base, mul_le_mul_of_nonneg_right small gapNonneg]

end Cartan.Proof.FoldedSquareBufferTransfer
