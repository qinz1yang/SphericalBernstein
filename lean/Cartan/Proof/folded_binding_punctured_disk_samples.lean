import Cartan.Spec.folded_binding_punctured_disk_samples
import Cartan.Lib.BindingDiskRadialUniqueness
import Cartan.Lib.BindingDiskChamberCoverage
import Cartan.Lib.BindingDiskSampleBlocks
import Cartan.Lib.SlabOrbitLabelReader

noncomputable section

open Set Metric
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open Folded SharpContinuation FoldedBindingCollar FoldedCenterPreparation BindingDiskAngularInversion
  BindingDiskSampleBlocks BindingDiskChamberCoverage FoldedBindingMatrix

set_option maxHeartbeats 1000000

private theorem root_scalar {param width : ℝ} {sectionMap : Field (Vec 4)}
    {angle : Field ℝ} {scalar : Vec 5 → ℝ} (positive : 0 < param)
    (root : CollarRoot param sectionMap width (dividedEquation param sectionMap scalar) angle)
    {time label : ℝ} (small : radiusAt param time < width) (valid : label ∈ labels) :
    let radial := radiusAt param time
    let angular := rootRay sectionMap angle time label
    radial * angular 2 = scalar (rayMatrix radial angular) := by
  intro radial angular
  have equation := root.solves (time,label) ⟨small,valid⟩
  change angular 2 - scalar (rayMatrix radial angular) / radial = 0 at equation
  rw [mul_comm]
  exact (eq_div_iff (BindingRadiusDifferential.radius_pos positive time).ne').mp (sub_eq_zero.mp equation)

private theorem disk_coverage {dim : ℕ} {param : ℝ} (positive : 0 < param) (rays : Field (Vec 3))
    {diskWidth bound limit width : ℝ}
    (limitPos : 0 < limit) (inDisk : limit ≤ diskWidth) (inUnit : limit ≤ 1) (within : width ≤ limit)
    (boundPos : 0 ≤ bound) (narrow : bound * limit ≤ 1/2) {scalar : Vec 5 → ℝ}
    (disk : DiskBounds diskWidth bound scalar)
    (units : ∀ time label, label ∈ labels → ‖rays time label‖ = 1)
    (solve : ∀ time label, radiusAt param time < width → label ∈ labels →
      radiusAt param time * rays time label 2 = scalar (rayMatrix (radiusAt param time) (rays time label)))
    (sweep : ∀ time target, radiusAt param time < width → target ∈ labels →
      ∃ label ∈ labels, ∃ scale > (0 : ℝ), rays time label 0 = scale * Real.cos target ∧ rays time label 1 = scale * Real.sin target)
    (point : Sphere (dim+5)) (inside : ‖Round.nonaxial dim point.val‖ ∈ Ioo 0 width) :
    (∃ time label, label ∈ labels ∧ radiusAt param time = ‖Round.nonaxial dim point.val‖ ∧
      ∃ rotation : Rotation, matrixBlock point.val = action rotation (rayMatrix (radiusAt param time) (rays time label)) ∧
        scalarBlock point.val = radiusAt param time * rays time label 2) ↔ scalarBlock point.val = scalar (matrixBlock point.val) := by
  let radial := ‖Round.nonaxial dim point.val‖
  let matrix := matrixBlock point.val
  have radPos : 0 < radial := inside.1
  have radSmall : radial < width := inside.2
  have matrixLe : ‖matrix‖ ≤ radial := matrix_le_radius point.val
  have radLimit := radSmall.trans_le within
  have radDisk := radLimit.trans_le inDisk
  change _ ↔ scalarBlock point.val = scalar matrix
  constructor
  · rintro ⟨time, label, valid, timeEq, rotation, matEq, heightEq⟩
    have solves := solve time label (timeEq.trans_lt radSmall) valid
    have sourceIn : rayMatrix (radiusAt param time) (rays time label) ∈ ball 0 diskWidth := by
      apply mem_ball_zero_iff.mpr
      rw [← (action rotation).norm_map, ← matEq]
      exact matrixLe.trans_lt radDisk
    exact heightEq.trans (solves.trans ((disk.rotated rotation _ sourceIn).symm.trans (congrArg scalar matEq.symm)))
  · intro onDisk
    have splitSq : ‖matrix‖ ^ 2 + scalarBlock point.val ^ 2 = radial ^ 2 := matrix_scalar_sq point.val
    have nonzero : matrix ≠ 0 := by
      intro zero
      have height := onDisk.trans ((congrArg scalar zero).trans disk.origin)
      rw [zero, norm_zero, height] at splitSq
      nlinarith only [splitSq, sq_pos_of_pos radPos]
    let unitVec := direction matrix
    have unit : ‖unitVec‖ = 1 := SlabOrbitLabelReader.direction_norm nonzero
    have original : matrix = ‖matrix‖ • unitVec := by
      simp [unitVec, direction, smul_smul, nonzero]
    let target := SlabOrbitLabelReader.labelOf unitVec
    have valid := SlabOrbitLabelReader.labelOf_mem unitVec
    obtain ⟨rotation, oriented⟩ := SlabOrbitLabelReader.unit_presents unit
    change unitVec = action rotation (diagonal (Real.cos target) (Real.sin target)) at oriented
    obtain ⟨time, timeEq⟩ := FoldedMeridianSampling.exists_logq positive ⟨radPos, radLimit.trans_le inUnit⟩
    have timeSmall := timeEq.trans_lt radSmall
    obtain ⟨label, labelIn, scale, scalePos, horizontal, vertical⟩ := sweep time target timeSmall valid
    let angular := rays time label
    let trial := rayMatrix radial angular
    let length := radial * scale
    have lenPos : 0 < length := mul_pos radPos scalePos
    have planeEq : diagonal (angular 0) (angular 1) = scale • diagonal (Real.cos target) (Real.sin target) := by
      rw [show angular 0 = _ from horizontal, show angular 1 = _ from vertical, diagonal_scale]
    have trialEq : action rotation trial = length • unitVec := by
      change action rotation (radial • diagonal (angular 0) (angular 1)) = (radial * scale) • unitVec
      rw [planeEq, smul_smul, map_smul, ← oriented]
    have trialNorm : ‖trial‖ = length := by
      rw [← (action rotation).norm_map, trialEq, norm_smul, Real.norm_eq_abs, abs_of_pos lenPos, unit, mul_one]
    have partition := ray_partition radial angular (units time label labelIn)
    change ‖trial‖ ^ 2 + (radial * angular 2) ^ 2 = radial ^ 2 at partition
    rw [trialNorm] at partition
    have lenLe : length ≤ radial := (sq_le_sq₀ lenPos.le radPos.le).mp (by linarith only [partition, sq_nonneg (radial * angular 2)])
    have trialIn : trial ∈ ball 0 diskWidth := mem_ball_zero_iff.mpr (trialNorm.trans_lt (lenLe.trans_lt radDisk))
    have solved := solve time label timeSmall labelIn
    rw [timeEq] at solved
    have trialHeight : scalar (length • unitVec) = radial * angular 2 := by
      rw [← trialEq, disk.rotated rotation trial trialIn]; exact solved.symm
    have equalRadii : ‖matrix‖ ^ 2 + scalar (‖matrix‖ • unitVec) ^ 2 = length ^ 2 + scalar (length • unitVec) ^ 2 := by
      rw [← original, ← onDisk, trialHeight, partition]; exact splitSq
    have same := (BindingDiskRadialUniqueness.radial_strictMono disk limitPos inDisk boundPos narrow unit).injOn
      (show ‖matrix‖ ∈ Ico 0 limit from ⟨norm_nonneg _, matrixLe.trans_lt radLimit⟩)
      (show length ∈ Ico 0 limit from ⟨lenPos.le, lenLe.trans_lt radLimit⟩) equalRadii
    have matrixEq : matrix = action rotation trial := original.trans (by rw [same, trialEq])
    have heightEq : scalarBlock point.val = radial * angular 2 := onDisk.trans ((congrArg scalar
      (original.trans (by rw [same] : ‖matrix‖ • unitVec = length • unitVec))).trans trialHeight)
    refine ⟨time,label,labelIn,timeEq,rotation,?_⟩
    rw [timeEq]
    exact ⟨matrixEq, heightEq⟩

set_option maxHeartbeats 8000000 in
theorem folded_binding_punctured_disk_samples : Cartan.Spec.folded_binding_punctured_disk_samples := by
  intro moving dim large param tube rows smooth sectionMap buffer polar diskWidth diskWidthPos bound boundPos
  have dimLarge : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr dimLarge)
  let limit := min diskWidth (min 1 ((1/2)/bound))
  have limitPos : 0 < limit := lt_min diskWidthPos (lt_min one_pos (div_pos (by norm_num) boundPos))
  have inDisk : limit ≤ diskWidth := min_le_left ..
  have inUnit : limit ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have small : bound * limit ≤ 1/2 := by
    rw [mul_comm]; exact (le_div_iff₀ boundPos).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨limit, limitPos, inDisk, ?_⟩
  intro width widthPos within scalar angle disk root
  intro point inside
  apply (samples_iff positive tube buffer angle point).trans
  apply disk_coverage positive (rootRay sectionMap angle) limitPos inDisk inUnit within boundPos.le small disk _ _ _ point inside
  · intro time label valid
    dsimp only [rootRay, sectionMap]
    exact FoldedEndpointAngularFrame.parallel_unit tube smooth buffer time (label := label) valid (angle time label)
  · intro time label timeSmall valid
    exact root_scalar (sectionMap := sectionMap) (angle := angle) positive root (time := time) (label := label) timeSmall valid
  · intro time target timeSmall valid
    exact realizes_direction tube smooth buffer root (time := time) timeSmall (target := target) valid

end Cartan.Proof
