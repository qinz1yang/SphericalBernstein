import Cartan.Lib.BindingSheetOrbitChords

noncomputable section

open Set Metric
open scoped NNReal

namespace Cartan.BindingSheetDiskCoordinates

open FoldedBindingDisk (Rotation)
open SharpContinuation (labels)
open FoldedSlabSpectralDistance (place)
open BindingSheetOrbitChords (key)
open CoreSlabOrbitCoordinates (front append)

theorem norm_key {radial : ℝ} (positive : 0 ≤ radial) (label : ℝ) (rotation : Rotation) :
    ‖key radial label rotation‖ = radial := by
  rw [key, norm_smul, FoldedSlabSpectralDistance.unit_direction, mul_one, Real.norm_eq_abs,
    abs_of_nonneg positive]

theorem disk_error {width : ℝ} {field : Field (Vec 3)}
    (small : ∀ radial ∈ Ioo 0 width, ∀ label ∈ labels, ‖field radial label‖ ≤ radial/32)
    (chords : ∀ radial ∈ Ioo 0 width, ∀ next ∈ Ioo 0 width, ∀ label ∈ labels, ∀ angle ∈ labels,
      ∀ left right : Rotation, dist (place left (field radial label)) (place right (field next angle)) ≤
        (13/32) * dist (key radial label left) (key next angle right)) :
    ∃ offset : Vec 5 → Vec 6, offset 0 = 0 ∧
      (∀ radial ∈ Ioo 0 width, ∀ label ∈ labels, ∀ rotation : Rotation,
        offset (key radial label rotation) = place rotation (field radial label)) ∧
      LipschitzOnWith (1/2) offset (ball 0 width) := by
  classical
  have rep (matrix : Vec 5) (nonzero : matrix ≠ 0) :
      ∃ label ∈ labels, ∃ rotation : Rotation, matrix = key ‖matrix‖ label rotation :=
    FoldedSlabSpectralDistance.presentation nonzero
  choose angle valid spin written using rep
  let offset (matrix : Vec 5) := if nz : matrix ≠ 0 then
    place (spin matrix nz) (field ‖matrix‖ (angle matrix nz)) else 0
  have atZero : offset 0 = 0 := by simp [offset]
  have ray {radial label : ℝ} (good : radial ∈ Ioo 0 width) (inside : label ∈ labels) (rotation : Rotation) :
      offset (key radial label rotation) = place rotation (field radial label) := by
    let matrix := key radial label rotation
    have size : ‖matrix‖ = radial := norm_key good.1.le ..
    have nz : matrix ≠ 0 := norm_pos_iff.mp (size.trans_gt good.1)
    have bound := chords ‖matrix‖ (size ▸ good) radial good _ (valid matrix nz) label inside (spin matrix nz) rotation
    rw [← written matrix nz, show key radial label rotation = matrix from rfl, dist_self, mul_zero] at bound
    exact (dite_eq_left nz : offset matrix = _).trans (dist_le_zero.mp bound)
  have mag {matrix : Vec 5} (nonzero : matrix ≠ 0) (inside : matrix ∈ ball 0 width) :
      ‖offset matrix‖ ≤ ‖matrix‖ / 32 := by
    have good : ‖matrix‖ ∈ Ioo 0 width := ⟨norm_pos_iff.mpr nonzero, mem_ball_zero_iff.mp inside⟩
    dsimp only [offset]; rw [dite_eq_left nonzero]
    change ‖BindingLevelRayDifferential.meridianEmbedding _ _‖ ≤ _
    rw [LinearIsometry.norm_map]; exact small _ good _ (valid matrix nonzero)
  refine ⟨offset, atZero, fun _ good _ inside rotation => ray good inside rotation,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro first firstMem second secondMem
  change dist (offset first) (offset second) ≤ (↑(1/2 : ℝ≥0) : ℝ) * dist first second
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  by_cases firstZero : first = 0
  · subst first; rw [atZero, dist_zero_left, dist_zero_left]
    by_cases secondZero : second = 0
    · simp [secondZero, atZero]
    · linarith [mag secondZero secondMem, norm_nonneg second]
  by_cases secondZero : second = 0
  · subst second; rw [atZero, dist_zero_right, dist_zero_right]; linarith [mag firstZero firstMem, norm_nonneg first]
  have good₁ : ‖first‖ ∈ Ioo 0 width := ⟨norm_pos_iff.mpr firstZero, mem_ball_zero_iff.mp firstMem⟩
  have good₂ : ‖second‖ ∈ Ioo 0 width := ⟨norm_pos_iff.mpr secondZero, mem_ball_zero_iff.mp secondMem⟩
  have bound := chords _ good₁ _ good₂ _ (valid first firstZero) _ (valid second secondZero) (spin first firstZero) (spin second secondZero)
  rw [← written first firstZero, ← written second secondZero] at bound
  rw [show offset first = _ from dite_eq_left firstZero, show offset second = _ from dite_eq_left secondZero]
  linarith [show 0 ≤ dist first second from dist_nonneg]

theorem block_bounds (first second : Vec 6) :
    dist (front first) (front second) ≤ dist first second ∧ dist (first 5) (second 5) ≤ dist first second := by
  have eqn := CoreSlabOrbitCoordinates.append_sq (front (first-second)) ((first-second) 5)
  rw [CoreSlabOrbitCoordinates.append_front] at eqn
  change ‖first-second‖ ^ 2 = ‖front first - front second‖ ^ 2 + (first 5 - second 5) ^ 2 at eqn
  rw [dist_eq_norm, dist_eq_norm, Real.dist_eq]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [sq_nonneg (first 5-second 5)]
  · apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs]; linarith [sq_nonneg ‖front first-front second‖]

theorem append_key (radial label : ℝ) (rotation : Rotation) :
    append (key radial label rotation) 0 = BindingLevelRayDifferential.meridianEmbedding rotation
      (radial • BindingSheetFrameEstimates.reference label) := by
  rw [map_smul]
  change append (radial • FoldedSlabRayCoordinates.matrixDirection label rotation) 0 =
    radial • append (FoldedSlabRayCoordinates.matrixDirection label rotation) 0
  ext index; refine Fin.lastCases ?_ (fun slot => ?_) index
  · exact (mul_zero radial).symm
  · simp [append]

end Cartan.BindingSheetDiskCoordinates
