import Cartan.Spec.folded_square_parallel_chord
import Cartan.Lib.FoldedTubeSignedSeparation
import Cartan.Lib.FoldedSignedParallelSpeed
import Cartan.Lib.FoldedStripSupportMetric

noncomputable section

open Set Filter
open scoped Topology

namespace Cartan.Proof

open FoldedSquareTube FoldedStripSupportMetric

private theorem finite_parallel_chord {data : MovingData} {param : ℝ} (tube : Folded.BufferedTube data param)
    (chart : FittedChart data param) (logq : ℝ) {first second : ℝ × ℝ} (left : first ∈ rectangle) (right : second ∈ rectangle) :
    (1 / 1026 : ℝ) * dist first second ≤ dist (strip (angularSlice data param) logq first) (strip (angularSlice data param) logq second) := by
  let points := angularSlice data param
  have expPos := Real.exp_pos (2 * logq)
  have domain : Real.exp (2 * logq) / (1 + Real.exp (2 * logq)) ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have signed := chart.signed _ domain
  have immersed := chart.immersed _ domain
  rw [chart.atLog logq] at signed immersed
  have regular (label : ℝ) (mem : label ∈ Ioo 0 (Real.pi / 6)) (height : ℝ) (ha : height ∈ heights) :
      sheetBounds points param logq label height ∧ (measureSlice points param logq label).length ≤ 8 := by
    have larger : |height| ≤ 1 / 2 ^ 15 := (abs_le.mpr ha).trans (by norm_num)
    have bound := tube.regular logq label height mem larger
    exact ⟨bound.1, bound.2.2⟩
  let distance := dist (strip points logq first) (strip points logq second)
  have feet : dist (points logq first.1) (points logq second.1) ≤ 2 * distance :=
    feet_distance left right signed.norm_eq_one (tube.support logq).2
  have separation := FoldedTubeSignedSeparation.signed_separation signed
    (fun label mem => (regular label mem 0 (by constructor <;> norm_num)).1) second.1 right.1 first.1 left.1
  have labelBound : dist first.1 second.1 ≤ 32 * distance := by
    change |first.1 - second.1| ≤ 32 * distance
    change |first.1 - second.1| ≤ 16 * dist (points logq first.1) (points logq second.1) at separation
    linarith only [separation, feet]
  have frame := FoldedMeridianParallelFrame.unit_normal_frame signed left.1 (immersed _ left.1)
  have heightOnly := same_foot_height (points := points) (time := logq) left.2 right.2 frame.1 frame.2
  have labelOnly := FoldedSignedParallelSpeed.signed_parallel_lipschitz signed immersed regular right.2 right.1 left.1
  rw [dist_comm second.1 first.1] at labelOnly
  have tri := dist_triangle (strip points logq first) (strip points logq second)
    (parallelSlice points logq first.1 second.2)
  change _ ≤ distance + dist (parallelSlice points logq second.1 second.2) (parallelSlice points logq first.1 second.2) at tri
  change dist first.2 second.2 ≤ 2 * dist (strip points logq first) (parallelSlice points logq first.1 second.2) at heightOnly
  have heightBound : dist first.2 second.2 ≤ 1026 * distance := by linarith only [heightOnly, tri, labelOnly, labelBound]
  have joined : dist first second ≤ 1026 * distance := by
    rw [Prod.dist_eq]
    exact max_le (by linarith only [labelBound, show 0 ≤ distance from dist_nonneg]) heightBound
  change _ ≤ distance
  linarith only [joined]

theorem folded_square_parallel_chord : Cartan.Spec.folded_square_parallel_chord := by
  intro data param tube chart
  refine ⟨1 / 1026, by norm_num, ?_⟩
  intro square hs first left second right
  let points := fittedPoints data param
  have positive (value : ℝ) (pos : 0 < value) (small : value < 1) :
      (1 / 1026 : ℝ) * dist first second ≤ dist (strip points value first) (strip points value second) := by
    let logq := Real.log (value / (1 - value)) / 2
    have inverse : Real.exp (2 * logq) / (1 + Real.exp (2 * logq)) = value := by
      rw [show 2 * logq = Real.log (value / (1 - value)) by dsimp only [logq]; ring,
        Real.exp_log (div_pos pos (sub_pos.mpr small))]
      field_simp [ne_of_gt (sub_pos.mpr small)]
      <;> ring
    have agree := chart.atLog logq
    rw [inverse] at agree
    have identify (pair : ℝ × ℝ) : strip points value pair = strip (angularSlice data param) logq pair := by
      change Real.cos pair.2 • fittedPoints data param value pair.1 + Real.sin pair.2 •
        FoldedMeridianParallelFrame.normalOf (fittedPoints data param value) pair.1 = _
      rw [agree]
      rfl
    rw [identify, identify]
    exact finite_parallel_chord tube chart logq left right
  rcases hs.1.eq_or_lt with zero | pos
  · subst square
    have limit := tendsto_nhdsWithin_mono_left Ioi_subset_Ici_self ((chart.axial first left).dist (chart.axial second right))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with value pos small
    exact positive value pos small
  · exact positive square pos hs.2

end Cartan.Proof
