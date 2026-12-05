import Cartan.Lib.BindingSheetSpectralGaps
import Cartan.Lib.FoldedSourceDirectionLabel
import Cartan.Lib.BindingLevelRayDifferential

noncomputable section

open Set Metric
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.BindingSheetOrbitChords

open Folded FoldedCenterPreparation SharpContinuation BindingSheetFrameEstimates BindingSheetMeridian
open FoldedBindingDisk (Rotation)
open FoldedSlabSpectralDistance (place packed)
open CoreSlabOrbitCoordinates (append)
open FoldedSlabRayCoordinates (matrixDirection)
open PhysicalChamberOrbitChords (block)

def key (radial label : ℝ) (rotation : Rotation) := radial • matrixDirection label rotation

theorem append_dist (first second : Vec 5) (value : ℝ) :
    dist (append first value) (append second value) = dist first second := by
  have diff : append first value - append second value = append (first-second) 0 := by
    ext index; refine Fin.lastCases ?_ (fun slot => ?_) index
    · change value - value = 0; exact sub_self _
    · simp [append]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm, diff, CoreSlabOrbitCoordinates.append_sq, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]

private theorem sample_key (radial label : ℝ) (rotation : Rotation) :
    place rotation (radial • reference label) = append (key radial label rotation) 0 := by
  change BindingLevelRayDifferential.meridianEmbedding rotation (radial • reference label) = _
  rw [map_smul]
  change radial • append (matrixDirection label rotation) 0 = append (radial • matrixDirection label rotation) 0
  ext index
  refine Fin.lastCases ?_ (fun slot => ?_) index
  · change radial * 0 = 0
    exact mul_zero _
  · simp [append]

private theorem orbit_distance (left right : Rotation) (point : Vec 3) :
    dist (place left point) (place right point) = ‖FoldedSpectralChord.orbit left (Polar.eigenvalues (packed point)) -
      FoldedSpectralChord.orbit right (Polar.eigenvalues (packed point))‖ := by
  change dist (append (frame.symm (block left (packed point))) (point 2))
    (append (frame.symm (block right (packed point))) (point 2)) = _
  rw [append_dist, frame.symm.dist_map, dist_eq_norm]
  change ‖(block left (packed point)).val - (block right (packed point)).val‖ = _
  rw [FoldedOrbitChordTransfer.matrix_eq, FoldedOrbitChordTransfer.matrix_eq]

theorem fixed_key {point source : Vec 3} (left right : Rotation) {constant : ℝ} (positive : 0 ≤ constant)
    (gaps : ∀ index, |sliceGap point index| ≤ constant * sliceGap source index) :
    dist (place left point) (place right point) ≤ constant * dist (place left source) (place right source) := by
  rw [orbit_distance, orbit_distance]
  apply FoldedSpectralChord.fixed_orbit_control positive
  have plane (value : Vec 3) (index : Fin 3) : FoldedGapSpectralRecovery.planeGap (packed value) index = sliceGap value index := by
    fin_cases index <;> rfl
  have bounded (index : Fin 3) : |FoldedGapSpectralRecovery.differences (Polar.eigenvalues (packed point)) index| ≤
      constant * |FoldedGapSpectralRecovery.differences (Polar.eigenvalues (packed source)) index| := by
    rw [FoldedGapSpectralRecovery.differences_eq, FoldedGapSpectralRecovery.differences_eq, abs_mul, abs_mul,
      abs_of_pos (FoldedGapSpectralRecovery.difference_scale_pos index)]
    have bound := (gaps index).trans (mul_le_mul_of_nonneg_left (le_abs_self _) positive)
    simpa only [plane, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left bound
      (FoldedGapSpectralRecovery.difference_scale_pos index).le
  have first := bounded 0
  have second := bounded 1
  have third := bounded 2
  simp only [FoldedGapSpectralRecovery.differences, Matrix.cons_val] at first second third
  have flip (row col : Fin 3) (estimate : |Polar.eigenvalues (packed point) row - Polar.eigenvalues (packed point) col| ≤
      constant * |Polar.eigenvalues (packed source) row - Polar.eigenvalues (packed source) col|) :
      |Polar.eigenvalues (packed point) col - Polar.eigenvalues (packed point) row| ≤
        constant * |Polar.eigenvalues (packed source) col - Polar.eigenvalues (packed source) row| := by
    rwa [abs_sub_comm (Polar.eigenvalues (packed point) col), abs_sub_comm (Polar.eigenvalues (packed source) col)]
  intro row col
  fin_cases row <;> fin_cases col
  · simp
  · exact first
  · exact second
  · exact flip 0 1 first
  · simp
  · exact flip 2 1 third
  · exact flip 0 2 second
  · exact third
  · simp

theorem scaled_parameters {radial next label angle : ℝ} (first : 0 ≤ radial) (second : 0 ≤ next)
    (valid : label ∈ labels) (other : angle ∈ labels) (left right : Rotation) :
    let chord := dist (key radial label left) (key next angle right)
    dist radial next ≤ chord ∧ radial * dist label angle ≤ 4 * chord ∧
      dist (key radial label left) (key radial label right) ≤ 2 * chord := by
  let chord := dist (key radial label left) (key next angle right)
  have keyNorm {radius : ℝ} (good : 0 ≤ radius) (value : ℝ) (rot : Rotation) : ‖key radius value rot‖ = radius := by
    rw [key, norm_smul, Real.norm_eq_abs, abs_of_nonneg good, FoldedSlabSpectralDistance.unit_direction, mul_one]
  have radiusLe : dist radial next ≤ chord := by
    rw [show chord = ‖key radial label left - key next angle right‖ from dist_eq_norm ..]
    simpa only [keyNorm first, keyNorm second] using (dist_norm_norm_le (key radial label left) (key next angle right))
  have oneRay : dist (key radial angle right) (key next angle right) = dist radial next := by
    simp only [key, dist_eq_norm, ← sub_smul, norm_smul, FoldedSlabSpectralDistance.unit_direction, mul_one]
  have rotGap {radius value : ℝ} (good : 0 ≤ radius) (inside : value ∈ labels) (index : Fin 3) :
      0 ≤ sliceGap (radius • reference value) index := by
    rw [FoldedOrbitGapForms.gap_smul]; exact mul_nonneg good (FoldedBufferSampleRecovery.source_gap_nonneg inside index)
  have sorted := FoldedSlabSpectralDistance.ordered_distance (rotGap first valid) (rotGap second other) left right
  simp only [sample_key, append_dist] at sorted
  have aligned : dist (key radial label right) (key next angle right) ≤ chord := by
    rw [← append_dist _ _ 0, ← sample_key, ← sample_key, FoldedSlabSpectralDistance.same_frame]
    exact sorted
  have angleLe := FoldedSourceDirectionLabel.label_dist_le valid other left right
  have move := dist_triangle (key radial label left) (key next angle right) (key radial angle right)
  rw [dist_comm (key next angle right) (key radial angle right), oneRay] at move
  have dir : radial * dist (matrixDirection label left) (matrixDirection angle right) ≤ chord + dist radial next := by
    simpa only [chord, key, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg first] using move
  change dist label angle ≤ 2 * dist (matrixDirection label left) (matrixDirection angle right) at angleLe
  have spin := dist_triangle (key radial label left) (key next angle right) (key radial label right)
  rw [dist_comm (key next angle right) (key radial label right)] at spin
  change _ ≤ chord + _ at spin
  refine ⟨radiusLe, ?_, by linarith only [spin, aligned]⟩
  nlinarith only [mul_le_mul_of_nonneg_left angleLe first, dir, radiusLe]

theorem orbit_chord {width : ℝ} {field : Field (Vec 3)}
    (gaps : ∀ radial ∈ Ioo 0 width, ∀ label ∈ labels, ∀ index,
      |sliceGap (field radial label) index| ≤ (1/8) * (radial * FoldedSquareTube.sourceGap label index))
    (angular : ∀ radial ∈ Ioo 0 width, ∀ first ∈ labels, ∀ second ∈ labels,
      dist (field radial first) (field radial second) ≤ radial/32 * dist first second)
    (radii : ∀ first ∈ Ioo 0 width, ∀ second ∈ Ioo 0 width, ∀ label ∈ labels,
      dist (field first label) (field second label) ≤ dist first second/32)
    {radial next label angle : ℝ} (first : radial ∈ Ioo 0 width) (second : next ∈ Ioo 0 width)
    (valid : label ∈ labels) (other : angle ∈ labels) (left right : Rotation) :
    dist (place left (field radial label)) (place right (field next angle)) ≤
      (13/32) * dist (key radial label left) (key next angle right) := by
  obtain ⟨radialLe, angleLe, spinLe⟩ := scaled_parameters first.1.le second.1.le valid other left right
  have spins := fixed_key (point := field radial label) (source := radial • reference label) left right
    (show (0:ℝ) ≤ 1/8 by norm_num) (fun index => FoldedOrbitGapForms.gap_smul radial (reference label) index ▸ gaps radial first label valid index)
  rw [sample_key, sample_key, append_dist (key radial label left) (key radial label right) 0] at spins
  have step := dist_triangle (place left (field radial label)) (place right (field radial label)) (place right (field next angle))
  rw [FoldedSlabSpectralDistance.same_frame] at step
  have both := dist_triangle (field radial label) (field radial angle) (field next angle)
  linarith only [spins, spinLe, both, step, angleLe, radialLe, angular radial first label valid angle other,
    radii radial first next second angle other]

end Cartan.BindingSheetOrbitChords
