import Cartan.Lib.BindingDiskAngularInversion
import Cartan.Lib.FoldedLogMeridianModel
import Cartan.Lib.BindingRadiusDifferential
import Cartan.Lib.CylinderLocationCoordinates
import Cartan.Lib.PolarSectionBlocks
import Cartan.Lib.FoldedGraphDiagonal

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius

namespace Cartan.BindingDiskSampleBlocks

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingCollar FoldedBindingMatrix
open FoldedLogMeridianWeights FoldedLogMeridianModel

set_option maxHeartbeats 650000

def matrixBlock {dim : ℕ} (point : Vec (dim + 6)) : Vec 5 := frame.symm (coordinates dim point).snd.fst

def scalarBlock {dim : ℕ} (point : Vec (dim + 6)) : ℝ := (coordinates dim point).snd.snd

def axialBlock {dim : ℕ} (point : Vec (dim + 6)) : Vec dim := (coordinates dim point).fst

private theorem back_norm {dim : ℕ} (point : Vec (dim + 6)) :
    ‖(coordinates dim point).snd‖ = ‖Round.nonaxial dim point‖ := by
  let inverseFrame := (split 5 1).trans (.withLpProdCongr 2 frame lastCoord)
  calc
    _ = ‖(split dim 6 point).snd‖ := inverseFrame.norm_map _
    _ = _ := by
      conv_lhs => rw [← Cylinder.join_axialPart_nonaxial' point, Polar.split_join_blocks]
      rfl

theorem matrix_scalar_sq {dim : ℕ} (point : Vec (dim + 6)) :
    ‖matrixBlock point‖ ^ 2 + scalarBlock point ^ 2 = ‖Round.nonaxial dim point‖ ^ 2 := by
  rw [← back_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp only [matrixBlock, scalarBlock, frame.symm.norm_map, Real.norm_eq_abs, sq_abs]

theorem matrix_le_radius {dim : ℕ} (point : Vec (dim + 6)) : ‖matrixBlock point‖ ≤ ‖Round.nonaxial dim point‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [matrix_scalar_sq point, sq_nonneg (scalarBlock point)])

private theorem axial_radius_sq {dim : ℕ} (point : Sphere (dim + 5)) :
    ‖axialBlock point.val‖ ^ 2 + ‖Round.nonaxial dim point.val‖ ^ 2 = 1 := by
  have unit := ((coordinates dim).norm_map point.val).trans (mem_sphere_zero_iff_norm.mp point.property)
  rw [axialBlock, ← back_norm, ← WithLp.prod_norm_sq_eq_of_L2 (coordinates dim point.val), unit, one_pow]

theorem diagonal_scale (scale horizontal vertical : ℝ) :
    diagonal (scale * horizontal) (scale * vertical) = scale • diagonal horizontal vertical := by
  ext index
  fin_cases index <;> simp [FoldedBindingMatrix.diagonal]

theorem ray_partition (radial : ℝ) (angular : Vec 3) (unit : ‖angular‖ = 1) :
    ‖radial • diagonal (angular 0) (angular 1)‖ ^ 2 + (radial * angular 2) ^ 2 = radial ^ 2 := by
  have coord := EuclideanSpace.real_norm_sq_eq angular
  rw [unit, one_pow, Fin.sum_univ_three] at coord
  have planeSq := FoldedGraphDiagonal.plane_norm_sq (angular 0) (angular 1)
  change ‖frame (diagonal (angular 0) (angular 1))‖ ^ 2 = _ at planeSq
  rw [frame.norm_map] at planeSq
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, planeSq]
  linear_combination -radial^2 * coord

private theorem model_radius {param : ℝ} (positive : 0 < param) (time : ℝ) : radius param time = radiusAt param time := by
  apply (sq_eq_sq₀ (radius_pos positive time).le (BindingRadiusDifferential.radius_pos positive time).le).mp
  have weights := unit_weights positive time
  have other := BindingRadiusDifferential.time_inverse_sq positive time
  change axis param time ^ 2 = _ at other
  linarith

private theorem blocks_ext {dim : ℕ} {first second : Vec (dim+6)}
    (axial : axialBlock first = axialBlock second) (matrix : matrixBlock first = matrixBlock second)
    (scalar : scalarBlock first = scalarBlock second) : first = second := by
  apply (coordinates dim).injective
  apply WithLp.ofLp_injective 2
  exact Prod.ext axial (WithLp.ofLp_injective 2 (Prod.ext (frame.symm.injective matrix) scalar))

private theorem placed_blocks {dim : ℕ} (unitAxis : Vec dim) (rotation : Rotation) (sample : Vec 4) :
    let placed := act rotation 1 (meridianPoint unitAxis sample)
    axialBlock placed = sample 2 • unitAxis ∧
      matrixBlock placed = action rotation (diagonal (sample 0) (sample 1)) ∧ scalarBlock placed = sample 3 := by
  dsimp only
  simp only [axialBlock, matrixBlock, scalarBlock, act, meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  change WithLp.toLp 2 ((1 : Matrix (Fin dim) (Fin dim) ℝ).mulVec (sample 2 • unitAxis).ofLp) = _ ∧ _
  rw [Matrix.one_mulVec, WithLp.toLp_ofLp]
  exact ⟨rfl,rfl,rfl⟩

def rayMatrix (radial : ℝ) (angular : Vec 3) : Vec 5 := radial • diagonal (angular 0) (angular 1)

private theorem model_orbit_iff {dim : ℕ} {param : ℝ} (positive : 0 < param) (sectionMap : Field (Vec 4))
    (angle : Field ℝ) (time label : ℝ) (point : Sphere (dim+5)) :
    let radial := radiusAt param time
    let angular := parallelSlice (sectionSlice sectionMap) time label (angle time label)
    point ∈ meridianOrbit dim (model param sectionMap angle time label) ↔
      radial = ‖Round.nonaxial dim point.val‖ ∧ ∃ rotation : Rotation,
        matrixBlock point.val = action rotation (rayMatrix radial angular) ∧ scalarBlock point.val = radial * angular 2 := by
  intro radial angular
  let sample := model param sectionMap angle time label
  have scaled : diagonal (sample 0) (sample 1) = rayMatrix radial angular := by
    change diagonal (radius param time * angular 0) (radius param time * angular 1) = _
    rw [model_radius positive time, diagonal_scale]; rfl
  have scalar : sample 3 = radial * angular 2 := congrArg (· * angular 2) (model_radius positive time)
  have axial : sample 2 = axis param time := rfl
  have axisPos := axis_pos positive time
  have weights := unit_weights positive time
  rw [model_radius positive time] at weights
  have radialPos := BindingRadiusDifferential.radius_pos positive time
  constructor
  · rintro ⟨unitAxis, unit, rotation, same⟩
    obtain ⟨first, second, third⟩ := placed_blocks unitAxis rotation sample
    have axisNorm : ‖axialBlock point.val‖ = axis param time := by
      rw [same, first, axial, norm_smul, Real.norm_eq_abs, abs_of_pos axisPos, unit, mul_one]
    have partition := axial_radius_sq point
    rw [axisNorm] at partition
    refine ⟨(sq_eq_sq₀ radialPos.le (norm_nonneg _)).mp (by linarith only [weights, partition]), rotation, ?_, ?_⟩
    · rw [same, second, scaled]
    · rw [same, third, scalar]
  · rintro ⟨radialEq, rotation, matrix, height⟩
    have partition := axial_radius_sq point
    rw [← radialEq] at partition
    have axialNorm : ‖axialBlock point.val‖ = axis param time :=
      (sq_eq_sq₀ (norm_nonneg _) axisPos.le).mp (by dsimp [radial] at partition; linarith only [partition, weights])
    let unitAxis := (axis param time)⁻¹ • axialBlock point.val
    have unit : ‖unitAxis‖ = 1 := by simp [unitAxis, norm_smul, Real.norm_eq_abs, abs_of_pos axisPos, axialNorm, axisPos.ne']
    obtain ⟨first, second, third⟩ := placed_blocks unitAxis rotation sample
    refine ⟨unitAxis, unit, rotation, blocks_ext ?_ ?_ ?_⟩
    · rw [first, axial]; simp [unitAxis, smul_smul, axisPos.ne']
    · rw [second, scaled]; exact matrix
    · rw [third, scalar]; exact height

theorem samples_iff {dim : ℕ} {param : ℝ} {moving : MovingData} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube moving param) (buffer : SectionBuffer (roundSection moving rows))
    (angle : Field ℝ) (point : Sphere (dim+5)) :
    let sectionMap := roundSection moving rows
    point ∈ FoldedEndpointOrbitClosure.samples dim (physicalAngularGraph param sectionMap angle) ↔
      ∃ time label, label ∈ labels ∧ radiusAt param time = ‖Round.nonaxial dim point.val‖ ∧
        ∃ rotation : Rotation, let angular := parallelSlice (sectionSlice sectionMap) time label (angle time label)
          matrixBlock point.val = action rotation (rayMatrix (radiusAt param time) angular) ∧
          scalarBlock point.val = radiusAt param time * angular 2 := by
  intro sectionMap
  constructor
  · rintro ⟨beta, betaIn, label, inside, member⟩
    let time := FoldedEndpointRadialWeights.logRadius (sectionMap beta label 2)
    rw [sample_eq positive tube buffer angle betaIn inside] at member
    exact ⟨time, label, inside, (model_orbit_iff positive sectionMap angle time label point).mp member⟩
  · rintro ⟨time, label, inside, data⟩
    obtain ⟨betaIn, eqn⟩ := model_eq_sample positive tube buffer angle time inside
    exact ⟨_, betaIn, label, inside, eqn ▸ (model_orbit_iff positive sectionMap angle time label point).mpr data⟩

end Cartan.BindingDiskSampleBlocks
