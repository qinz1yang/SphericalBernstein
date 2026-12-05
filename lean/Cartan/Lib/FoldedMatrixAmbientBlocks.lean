import Cartan.Lib.FoldedMatrixCovariants
import Cartan.Lib.FoldedOrbitLift
import Cartan.Lib.PolarActionLinearIsometry

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Cartan.FoldedMatrixAmbientBlocks

open FoldedMatrixCovariants

def sourceAxis (dim : ℕ) : Vec (dim + 5) →L[ℝ] Vec dim := LinearMap.toContinuousLinearMap {
  toFun := fun point => ((split dim 5) point).fst
  map_add' := by intro first second; rw [map_add]; rfl
  map_smul' := by intro scalar point; rw [map_smul]; rfl }

def sourceFive (dim : ℕ) : Vec (dim + 5) →L[ℝ] Vec 5 := LinearMap.toContinuousLinearMap {
  toFun := fun point => ((split dim 5) point).snd
  map_add' := by intro first second; rw [map_add]; rfl
  map_smul' := by intro scalar point; rw [map_smul]; rfl }

def sourceMatrix (dim : ℕ) : Vec (dim + 5) →L[ℝ] Mat :=
  traceFree.subtypeL.comp (frame.toContinuousLinearEquiv.toContinuousLinearMap.comp (sourceFive dim))

def coordMap : Mat →L[ℝ] Vec 5 := LinearMap.toContinuousLinearMap {
  toFun := frameCoords
  map_add' := by
    intro first second; ext slot; fin_cases slot <;> norm_num [frameCoords] <;> ring
  map_smul' := by
    intro scalar point; ext slot; fin_cases slot <;> norm_num [frameCoords] <;> ring }

def assemble (dim : ℕ) : (Vec dim × (Mat × ℝ)) →L[ℝ] Vec (dim + 6) := LinearMap.toContinuousLinearMap {
  toFun := fun parts => (coordinates dim).symm (WithLp.toLp 2 (parts.1,
    WithLp.toLp 2 (frame (coordMap parts.2.1), parts.2.2)))
  map_add' := by
    intro first second
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    rw [← (coordinates dim).symm.map_add]
    rfl
  map_smul' := by
    intro scalar parts
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    rw [← (coordinates dim).symm.map_smul]
    rfl }

theorem act_meridian (rotation : Rotation) {dim : ℕ} (axis : Vec dim) (sample : Vec 4) :
    act rotation 1 (Folded.meridianPoint axis sample) = assemble dim
      (sample 2 • axis, spin rotation (diagonal (sample 0) (sample 1)), sample 3) := by
  let target := conjugate rotation (frame !₂[sample 0, sample 1, 0, 0, 0])
  have recover : frame (coordMap (spin rotation (diagonal (sample 0) (sample 1)))) = target :=
    frame.apply_symm_apply target
  unfold act Folded.meridianPoint
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (coordinates dim).symm (WithLp.toLp 2
    (WithLp.toLp 2 ((1 : Matrix (Fin dim) (Fin dim) ℝ).mulVec (sample 2 • axis).ofLp),
    WithLp.toLp 2 (target, sample 3))) = (coordinates dim).symm (WithLp.toLp 2
    (sample 2 • axis, WithLp.toLp 2 (frame (coordMap (spin rotation (diagonal (sample 0) (sample 1)))), sample 3)))
  rw [recover, Matrix.one_mulVec, WithLp.toLp_ofLp]

theorem norm_act_meridian (rotation : Rotation) {dim : ℕ} (axis : Vec dim) (ha : ‖axis‖ = 1) (sample : Vec 4) :
    ‖act rotation 1 (Folded.meridianPoint axis sample)‖ = ‖sample‖ := by
  rw [Polar.norm_polar_act, Folded.meridianPoint, LinearIsometryEquiv.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖sample 2 • axis‖ ^ 2 + ‖WithLp.toLp 2 (frame !₂[sample 0, sample 1, 0, 0, 0], sample 3)‖ ^ 2 = _
  rw [norm_smul, ha, mul_one, WithLp.prod_norm_sq_eq_of_L2]
  change ‖sample 2‖ ^ 2 + (‖frame !₂[sample 0, sample 1, 0, 0, 0]‖ ^ 2 + ‖sample 3‖ ^ 2) = _
  rw [frame.norm_map, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_four]
  norm_num [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring

theorem act_meridian_direction (rotation : Rotation) {dim : ℕ} (axis : Vec dim) (ha : ‖axis‖ = 1) (sample : Vec 4) :
    act rotation 1 (Folded.meridianPoint axis (direction sample)) = direction (act rotation 1 (Folded.meridianPoint axis sample)) := by
  rw [direction, direction, norm_act_meridian rotation axis ha, act_meridian, act_meridian, ← map_smul]
  apply congrArg (assemble dim)
  ext1
  · change (‖sample‖⁻¹ * sample 2) • axis = ‖sample‖⁻¹ • (sample 2 • axis)
    rw [smul_smul]
  · apply Prod.ext
    · change spin rotation (diagonal (‖sample‖⁻¹ * sample 0) (‖sample‖⁻¹ * sample 1)) = _
      rw [← diagonal_scale, spin_scale]; rfl
    · rfl

theorem norm_source_presentation (rotation : Rotation) {dim : ℕ} (point : Sphere (dim + 4))
    {beta label : ℝ} (hb : beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hm : FoldedOrbitLift.matrixPart point = conjugate rotation (frame !₂[(sourceSection beta label) 0,
      (sourceSection beta label) 1, 0, 0, 0])) : ‖sourceFive dim point.val‖ = Real.sin beta := by
  have eqn : ‖sourceFive dim point.val‖ = ‖(!₂[(sourceSection beta label) 0, (sourceSection beta label) 1, 0, 0, 0] : Vec 5)‖ := by
    calc
      _ = ‖FoldedOrbitLift.matrixPart point‖ := (frame.norm_map _).symm
      _ = _ := by rw [hm, Polar.norm_polar_conjugate, frame.norm_map]
  rw [eqn]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) hs).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [sourceSection, Fin.sum_univ_succ]
  linear_combination Real.sin beta ^ 2 * (Real.sin_sq_add_cos_sq label)

theorem smooth_cubic : ContDiff ℝ ∞ cubic := by
  have hentry (row col : Fin 3) : ContDiff ℝ ∞ (fun matrix : Mat => matrix row col) :=
    (Matrix.entryLinearMap ℝ ℝ row col : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff
  unfold cubic
  simp only [Matrix.det_fin_three]
  repeat' first | exact hentry _ _ | exact contDiff_const | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | apply ContDiff.neg

theorem smooth_velocity : ContDiff ℝ ∞ velocity := by
  have hc := smooth_cubic
  unfold velocity FoldedMatrixCovariants.quadratic
  fun_prop

end Cartan.FoldedMatrixAmbientBlocks
