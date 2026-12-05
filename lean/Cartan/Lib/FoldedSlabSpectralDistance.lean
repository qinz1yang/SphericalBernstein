import Cartan.Lib.FoldedSlabRayCoordinates
import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.FoldedGraphChamber
import Cartan.Lib.FoldedChamberChordCoordinates

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.FoldedSlabSpectralDistance

open FoldedSlabRayCoordinates FoldedBindingDisk CoreSlabOrbitCoordinates
open FoldedOrbitChordTransfer FoldedChamberChordCoordinates FoldedGapSpectralRecovery
open PhysicalChamberOrbitChords (block)

abbrev packed (sample : Vec 3) : Vec 4 := !₂[sample 0,sample 1,0,sample 2]

abbrev sourceSample (label : ℝ) : Vec 3 := !₂[Real.cos label,Real.sin label,0]

abbrev place (rotation : Rotation) (sample : Vec 3) : Vec 6 :=
  append (rotatedMatrix rotation (sample 0) (sample 1)) (sample 2)

theorem unit_direction (label : ℝ) (rotation : Rotation) : ‖matrixDirection label rotation‖ = 1 := by
  change ‖frame.symm (conjugate rotation (FoldedGraphDiagonal.circle label))‖ = 1
  rw [frame.symm.norm_map, Polar.norm_polar_conjugate, FoldedGraphDiagonal.circle_norm]

theorem presentation {vec : Vec 5} (nonzero : vec ≠ 0) :
    ∃ label ∈ SharpContinuation.labels, ∃ rotation, vec = ‖vec‖ • matrixDirection label rotation := by
  have unit : ‖frame (‖vec‖⁻¹ • vec)‖ = 1 := by
    rw [frame.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)]
  obtain ⟨label, valid, rotation, eq⟩ := FoldedGraphChamber.unit_presentation _ unit
  have normalized : ‖vec‖⁻¹ • vec = matrixDirection label rotation := by
    apply frame.injective
    exact eq.trans (frame.apply_symm_apply _).symm
  exact ⟨label,valid,rotation, by rw [← normalized, smul_inv_smul₀ (norm_ne_zero_iff.mpr nonzero)]⟩

theorem same_frame (rotation : Rotation) (first second : Vec 3) :
    dist (place rotation first) (place rotation second) = dist first second := by
  change dist (rotate rotation (BindingCayleyColumns.insertMeridian first))
    (rotate rotation (BindingCayleyColumns.insertMeridian second)) = _
  rw [(rotate rotation).dist_map, dist_eq_norm, ← map_sub, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, BindingCayleyColumns.inner_insert, real_inner_self_eq_norm_sq]

private theorem place_dist_sq (left right : Rotation) (first second : Vec 3) :
    dist (place left first) (place right second) ^ 2 =
      ‖block left (packed first) - block right (packed second)‖ ^ 2 + (first 2 - second 2) ^ 2 := by
  rw [dist_eq_norm]
  have subEq : place left first - place right second =
      append (frame.symm (block left (packed first)) - frame.symm (block right (packed second)))
        (first 2 - second 2) := by ext index; fin_cases index <;> rfl
  rw [subEq, append_sq, ← map_sub, frame.symm.norm_map]

theorem ordered_distance {first second : Vec 3} (ordered : ∀ index, 0 ≤ sliceGap first index)
    (nextOrdered : ∀ index, 0 ≤ sliceGap second index) (left right : Rotation) :
    dist first second ≤ dist (place left first) (place right second) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [← same_frame 1 first second, place_dist_sq, place_dist_sq]
  exact add_le_add (ordered_block_le left right (sorted_of_gaps (point := packed first) ordered)
    (sorted_of_gaps (point := packed second) nextOrdered)) le_rfl

theorem fixed_distance {label : ℝ} (valid : label ∈ SharpContinuation.labels) {target : Vec 3}
    {lower : ℝ} (positive : 0 < lower)
    (gaps : ∀ index, lower * sliceGap (sourceSample label) index ≤ sliceGap target index)
    (left right : Rotation) : dist (matrixDirection label left) (matrixDirection label right) ≤
      lower⁻¹ * dist (place left target) (place right target) := by
  let base := packed (sourceSample label)
  let image := packed target
  have comp := eigen_bound_of_gaps (coord := base) (target := image) positive
    (FoldedBufferSampleRecovery.source_gap_nonneg valid) gaps
  have control := FoldedSpectralChord.fixed_orbit_control (inv_nonneg.mpr positive.le) comp left right
  have coords : dist (matrixDirection label left) (matrixDirection label right) =
      ‖block left base - block right base‖ := by
    change dist (frame.symm (block left base)) (frame.symm (block right base)) = _
    rw [frame.symm.dist_map, dist_eq_norm]
  have targetEq : dist (place left target) (place right target) = ‖block left image - block right image‖ := by
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    simp only [place_dist_sq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, image]
  rw [coords,targetEq]
  change ‖(block left base).val - (block right base).val‖ ≤
    lower⁻¹ * ‖(block left image).val - (block right image).val‖
  simpa only [matrix_eq] using control

theorem direction_distance (rotation : Rotation) (first second : ℝ) :
    dist (matrixDirection first rotation) (matrixDirection second rotation) ≤ 2 * dist first second := by
  change dist (FoldedBindingMatrix.action rotation (FoldedBindingMatrix.diagonal _ _))
    (FoldedBindingMatrix.action rotation (FoldedBindingMatrix.diagonal _ _)) ≤ _
  rw [(FoldedBindingMatrix.action rotation).dist_map, Real.dist_eq]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))).mp
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  have cosSq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (Real.abs_cos_sub_cos_le first second)
  have sinSq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (Real.abs_sin_sub_sin_le first second)
  simp only [sq_abs] at cosSq sinSq
  simp [FoldedBindingMatrix.diagonal, Fin.sum_univ_succ, mul_pow, sq_abs]
  nlinarith only [cosSq,sinSq,sq_nonneg (first - second)]

end Cartan.FoldedSlabSpectralDistance
