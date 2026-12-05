import Cartan.Lib.BindingSheetMeridianChords
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.SquareParallelWallReflection
import Cartan.Lib.FoldedSlabSpectralDistance

noncomputable section

open Set Metric
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.BindingSheetSpectralGaps

open Folded FoldedCenterPreparation SharpContinuation BindingSheetMeridian BindingSheetFrameEstimates
open FoldedSquareTube (sourceGap)

theorem norm_from_radial {Target : Type*} [NormedAddCommGroup Target] {width : ℝ} {field : ℝ → Target}
    (small : ∀ radial ∈ Ioo 0 width, ‖field radial‖ ≤ 2 * radial)
    (chords : ∀ first ∈ Ioo 0 width, ∀ second ∈ Ioo 0 width, dist (field first) (field second) ≤ dist first second / 32)
    {radial : ℝ} (inside : radial ∈ Ioo 0 width) : ‖field radial‖ ≤ radial / 32 := by
  by_contra! large
  let probe := min (radial/2) ((‖field radial‖ - radial/32)/4)
  have pos : 0 < probe := lt_min (by linarith only [inside.1]) (by linarith only [large])
  have below : probe ≤ radial := (min_le_left ..).trans (by linarith only [inside.1])
  have good : probe ∈ Ioo 0 width := ⟨pos,below.trans_lt inside.2⟩
  have diff := chords radial inside probe good
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr below), dist_eq_norm] at diff
  have sumLe := norm_add_le (field radial - field probe) (field probe)
  rw [sub_add_cancel] at sumLe
  linarith only [sumLe, small probe good, diff, (min_le_right (radial/2) ((‖field radial‖-radial/32)/4)), large, pos]

theorem relative_gaps {field : ℝ → Vec 3} {radial label : ℝ} (nonneg : 0 ≤ radial) (valid : label ∈ labels)
    (size : ‖field label‖ ≤ radial/32)
    (chords : ∀ angle ∈ labels, dist (field label) (field angle) ≤ radial/32 * dist label angle)
    (vanish : ∀ angle ∈ labels, ∀ index, sourceGap angle index = 0 → sliceGap (field angle) index = 0)
    (index : Fin 3) : |sliceGap (field label) index| ≤ (1/8) * (radial * sourceGap label index) := by
  rcases FoldedSquareSourceGapBounds.sourceGap_control valid index with large | ⟨angle, inside, zero, distance⟩
  · have gap := FoldedOrbitGapForms.gap_abs_le (field label) index
    nlinarith only [gap, size, mul_le_mul_of_nonneg_left large nonneg]
  · have gap := FoldedOrbitGapForms.gap_abs_le (field label - field angle) index
    rw [FoldedOrbitGapForms.gap_sub, vanish angle inside index zero, sub_zero, ← dist_eq_norm] at gap
    have product := mul_le_mul_of_nonneg_left distance nonneg
    nlinarith only [gap, chords angle inside, product, mul_nonneg nonneg (FoldedBufferSampleRecovery.source_gap_nonneg valid index)]

private theorem error_size {param radial label : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ}
    (positive : 0 < radial) (unit : ‖parallelSlice (sectionSlice sectionMap)
      (BindingSheetRadiusHeight.logAt param radial) label (BindingSheetRadiusHeight.polarHeight param height radial label)‖ = 1) :
    ‖error param sectionMap height radial label‖ ≤ 2 * radial := by
  unfold error
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos positive]
  have sumLe := norm_sub_le (parallelSlice (sectionSlice sectionMap) (BindingSheetRadiusHeight.logAt param radial)
    label (BindingSheetRadiusHeight.polarHeight param height radial label)) (reference label)
  rw [unit, reference_norm] at sumLe
  linarith only [mul_le_mul_of_nonneg_left sumLe positive.le]

private theorem error_wall (moving : MovingData) (rows : BandRows) (param radial angle : ℝ)
    (height : Field ℝ) (index : Fin 3) (zero : sourceGap angle index = 0) :
    sliceGap (error param (roundSection moving rows) height radial angle) index = 0 := by
  simp only [error, FoldedOrbitGapForms.gap_smul, FoldedOrbitGapForms.gap_sub]
  rw [FoldedInteriorAngularChart.parallel_at_logSquare,
    SquareParallelWallReflection.wall_gap_zero _ _ _ _ _ index zero]
  change radial * (0 - sourceGap angle index) = 0
  rw [zero]; ring

theorem collar {moving : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube moving param)
    {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows)) :
    ∃ width > (0 : ℝ), width ≤ 1/2 ∧ ∀ height : Field ℝ, ChamberSmooth height →
      ContinuousOn (Function.uncurry height) (univ ×ˢ labels) →
      (∀ time label, label ∈ labels → height time (-label) = -height time label) →
      ClosedJet param (roundSection moving rows) height →
      let err := error param (roundSection moving rows) height
      (∀ radial ∈ Ioo 0 width, ∀ label ∈ labels, ‖err radial label‖ ≤ radial/32 ∧
        ∀ index, |sliceGap (err radial label) index| ≤ (1/8) * (radial * sourceGap label index)) ∧
      (∀ radial ∈ Ioo 0 width, ∀ first ∈ labels, ∀ second ∈ labels,
        dist (err radial first) (err radial second) ≤ radial/32 * dist first second) ∧
      (∀ first ∈ Ioo 0 width, ∀ second ∈ Ioo 0 width, ∀ label ∈ labels,
        dist (err first label) (err second label) ≤ dist first second / 32) := by
  obtain ⟨width, pos, half, bounds⟩ := BindingSheetMeridianChords.collar positive tube caps buffer
  refine ⟨width, pos, half, ?_⟩
  intro height smooth cont odd jet
  obtain ⟨angleChord, radialChord⟩ := bounds height smooth cont odd jet
  refine ⟨?_, angleChord, radialChord⟩
  intro radial inside label valid
  have size : ‖error param (roundSection moving rows) height radial label‖ ≤ radial/32 := by
    apply norm_from_radial (field := fun radius => error param (roundSection moving rows) height radius label)
      (width := width) _ (fun first hm second hn => radialChord first hm second hn label valid) inside
    intro radius reach
    exact error_size reach.1 (FoldedEndpointAngularFrame.parallel_unit tube (fun band => (caps band).1) buffer
      (BindingSheetRadiusHeight.logAt param radius) valid (BindingSheetRadiusHeight.polarHeight param height radius label))
  exact ⟨size, relative_gaps inside.1.le valid size (angleChord radial inside label valid)
    (fun angle _ => error_wall moving rows param radial angle height)⟩

end Cartan.BindingSheetSpectralGaps
