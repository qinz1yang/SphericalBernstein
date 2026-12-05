import Cartan.Lib.PhysicalBaseMatrixInverse
import Cartan.Lib.PhysicalBaseRayRecovery

noncomputable section

open Real Set
open scoped ContDiff

namespace Cartan.PhysicalBasePositionRecovery

open FoldedBindingAmbient FoldedBindingMatrix PhysicalBaseRayRecovery PhysicalBaseMatrixInverse

def radialOf {dim : ℕ} (raw : RayBlocks dim) := 1 - ‖raw.1‖ ^ 2

def readParams {dim : ℕ} (center : PhysicalCenter) (raw : RayBlocks dim) : ℝ × ℝ :=
  (radialOf raw, raw.2.2 / radialRowAt center.baseStretch center.base.height (radialOf raw))

theorem radial_sample {dim : ℕ} (center : PhysicalCenter) (rotation : Rotation) {axis : Vec dim}
    (unit : ‖axis‖ = 1) (beta label : ℝ) :
    radialOf (rawBlocks center rotation axis beta label) = sin beta ^ 2 := by
  change 1 - ‖cos beta • axis‖ ^ 2 = _
  rw [norm_smul, unit, mul_one, Real.norm_eq_abs, sq_abs]
  linarith only [sin_sq_add_cos_sq beta]

theorem height_pos {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {radial : ℝ} (member : radial ∈ Icc (0 : ℝ) 1) :
    0 < radialRowAt center.baseStretch center.base.height radial :=
  (bounds.2.2.1 radial member 0 ⟨le_rfl, zero_le_one⟩).1

theorem params_sample {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (beta label : ℝ) :
    readParams center (rawBlocks center rotation axis beta label) =
      (sin beta ^ 2, sin beta ^ 3 * sin (3 * label)) := by
  rw [readParams, radial_sample center rotation unit]
  apply Prod.ext
  · rfl
  · exact mul_div_cancel_right₀ _ (height_pos bounds ⟨sq_nonneg _, sin_sq_le_one _⟩).ne'

theorem params_smooth {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (raw : RayBlocks dim) (member : radialOf raw ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (readParams center) raw := by
  have radial : ContDiff ℝ ∞ (radialOf (dim := dim)) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have row := PhysicalBaseTurnScalars.row_smooth (show (0 : ℝ) < center.baseStretch by exact_mod_cast bounds.1.1)
    member center.base.height
  exact radial.contDiffAt.prodMk (ContDiffAt.div (f := fun raw : RayBlocks dim => raw.2.2) (by fun_prop)
    (row.comp raw radial.contDiffAt) (height_pos bounds member).ne')

def recoverBlocks {dim : ℕ} (center : PhysicalCenter) (raw : RayBlocks dim) : Vec dim × Vec 5 :=
  (raw.1, recoverMatrix center (readParams center raw, raw.2.1))

theorem blocks_sample {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (beta label : ℝ) :
    recoverBlocks center (rawBlocks center rotation axis beta label) =
      (cos beta • axis, plane rotation (sin beta * cos label, sin beta * sin label)) := by
  rw [recoverBlocks, params_sample bounds rotation unit]
  exact Prod.ext rfl (recover_turned bounds rotation beta label)

theorem blocks_smooth {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (beta label : ℝ) :
    ContDiffAt ℝ ∞ (recoverBlocks center) (rawBlocks center rotation axis beta label) := by
  let raw := rawBlocks center rotation axis beta label
  have member : radialOf raw ∈ Icc (0 : ℝ) 1 := by
    rw [radial_sample center rotation unit]; exact ⟨sq_nonneg _, sin_sq_le_one _⟩
  have params := params_smooth bounds raw member
  have matrix := PhysicalBaseMatrixInverse.smooth_at_sample bounds beta label raw.2.1
  rw [← params_sample bounds rotation unit beta label] at matrix
  exact contDiffAt_fst.prodMk (matrix.comp (f := fun data : RayBlocks dim => (readParams center data, data.2.1))
    raw (params.prodMk (by fun_prop)))

def recover {dim : ℕ} (center : PhysicalCenter) : Vec (dim + 6) → Vec (dim + 5) :=
  (sourceCoords dim).symm ∘ recoverBlocks center ∘ unscale ∘ targetCoords dim

theorem recover_sample {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (beta label : ℝ) :
    recover center (act rotation 1 (Folded.meridianPoint axis (physicalFrame center beta label).1)) =
      PhysicalSignedTube.sourceSample rotation axis beta label := by
  apply (sourceCoords dim).injective
  rw [recover, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [Function.comp_apply, target_sample, unscale_normalize, blocks_sample bounds rotation unit, source_sample]

theorem recover_smooth {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (beta label : ℝ) :
    ContDiffAt ℝ ∞ (recover center)
      (act rotation 1 (Folded.meridianPoint axis (physicalFrame center beta label).1)) := by
  let point := act rotation 1 (Folded.meridianPoint axis (physicalFrame center beta label).1)
  have scale : ContDiffAt ℝ ∞ unscale (targetCoords dim point) := by
    rw [target_sample]; exact unscale_smooth _
  have blocks : ContDiffAt ℝ ∞ (recoverBlocks center) (unscale (targetCoords dim point)) := by
    rw [target_sample, unscale_normalize]; exact blocks_smooth bounds rotation unit beta label
  exact (sourceCoords dim).symm.contDiff.contDiffAt.comp point
    (blocks.comp point (scale.comp point (targetCoords dim).contDiff.contDiffAt))

end Cartan.PhysicalBasePositionRecovery
