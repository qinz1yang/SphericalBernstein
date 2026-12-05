import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Proof.FoldedSquareBufferTransfer

open Filter Set FoldedSquareTube
open scoped Topology

theorem transferChord {reference points : Field (Vec 3)} {chord tolerance : ℝ}
    (small : tolerance ≤ chord / 2) (lower : ChordLower reference chord)
    (close : StripPerturbation reference points tolerance) : ChordLower points (chord / 2) := by
  intro square inSquares first inFirst second inSecond
  let actual := strip points square
  let fitted := strip reference square
  let error := fun pair => actual pair - fitted pair
  have triangle : dist (fitted first) (fitted second) ≤
      dist (actual first) (actual second) + dist (error first) (error second) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    calc
      ‖fitted first - fitted second‖ = ‖(actual first - actual second) - (error first - error second)‖ := by
        congr 1
        dsimp only [error]
        abel
      _ ≤ _ := norm_sub_le _ _
  have increments : dist (error first) (error second) ≤ tolerance * dist first second :=
    close.increments square inSquares first inFirst second inSecond
  have chordBound : chord * dist first second ≤ dist (fitted first) (fitted second) :=
    lower square inSquares first inFirst second inSecond
  change chord / 2 * dist first second ≤ dist (actual first) (actual second)
  linarith [mul_le_mul_of_nonneg_right small (dist_nonneg (x := first) (y := second))]

theorem labelDerivative_lower {points : Field (Vec 3)} {lower square label height : ℝ}
    (chords : ChordLower points lower) (inSquares : square ∈ Ico (0 : ℝ) 1)
    (inLabels : label ∈ labels) (inHeights : height ∈ heights)
    (smooth : DifferentiableAt ℝ (fun angle => parallelSlice points square angle height) label) :
    lower ≤ ‖deriv (fun angle => parallelSlice points square angle height) label‖ := by
  let curve := fun angle => parallelSlice points square angle height
  have width : -(Real.pi / 6) < Real.pi / 6 := by linarith [Real.pi_pos]
  have : (𝓝[labels \ {label}] label).NeBot :=
    accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc width label inLabels).accPt)
  have limit : Tendsto (slope curve label) (𝓝[labels \ {label}] label) (𝓝 (deriv curve label)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp smooth.hasDerivAt.hasDerivWithinAt
  apply ge_of_tendsto limit.norm
  filter_upwards [self_mem_nhdsWithin] with other inPunctured
  have distinct : other ≠ label := inPunctured.2
  have chordBound := chords square inSquares (other, height) ⟨inPunctured.1, inHeights⟩
    (label, height) ⟨inLabels, inHeights⟩
  have numerator : lower * |other - label| ≤ ‖curve other - curve label‖ := by
    rw [dist_prod_same_right, Real.dist_eq, dist_eq_norm] at chordBound
    exact chordBound
  rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
  exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr distinct))).2 numerator

end Cartan.Proof.FoldedSquareBufferTransfer
