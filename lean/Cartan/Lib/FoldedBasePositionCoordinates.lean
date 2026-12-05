import Cartan.Lib.PhysicalChamberOrbitChords
import Cartan.Lib.FoldedGraphDiagonal
import Cartan.Lib.FoldedSliceFrame

noncomputable section

namespace Cartan.FoldedBasePositionCoordinates

open Real FoldedGraphDiagonal
open scoped Matrix.Norms.Frobenius

def rawHeight (center : PhysicalCenter) (beta label : ℝ) :=
  sin beta ^ 3 * sin (3 * label) * radialRowAt center.baseStretch center.base.height (sin beta ^ 2)

def turnValue (center : PhysicalCenter) (beta label : ℝ) :=
  turnField center.baseStretch center.turnStretch center.base (sin beta ^ 2) (sin (3 * label) ^ 2)

def positionAngle (center : PhysicalCenter) (beta label : ℝ) :=
  label + arctan (sin (3 * label) * cos (3 * label) * turnValue center beta label)

def scale (height : ℝ) := (√(1 + height ^ 2))⁻¹

theorem scale_pos (height : ℝ) : 0 < scale height := by unfold scale; positivity

private def ray (beta height : ℝ) : Vec 4 := !₂[sin beta, 0, cos beta, height]

private theorem ray_norm (beta height : ℝ) : ‖ray beta height‖ = √(1 + height ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (ray beta height)), FoldedSlice.norm4_sq]
  congr 1
  change sin beta ^ 2 + 0 ^ 2 + cos beta ^ 2 + height ^ 2 = _
  linarith only [sin_sq_add_cos_sq beta]

theorem position_section (center : PhysicalCenter) (beta label : ℝ) :
    let height := rawHeight center beta label
    let angle := positionAngle center beta label
    let radius := scale height * sin beta
    (physicalFrame center beta label).1 = !₂[radius * cos angle, radius * sin angle,
      scale height * cos beta, sin (arctan height)] := by
  let height := rawHeight center beta label
  let angle := positionAngle center beta label
  change rotateSection angle (‖ray beta height‖⁻¹ • ray beta height) = _
  rw [ray_norm]
  ext index
  fin_cases index <;> simp [rotateSection, ray, scale, sin_arctan, div_eq_mul_inv, height, angle] <;> ring

theorem position_blocks {dim : ℕ} (center : PhysicalCenter) (beta label : ℝ)
    (rotation : Rotation) (axis : Vec dim) :
    let height := rawHeight center beta label
    coordinates dim (act rotation 1 (Folded.meridianPoint axis (physicalFrame center beta label).1)) =
      WithLp.toLp 2 (scale height • (cos beta • axis), WithLp.toLp 2
        ((scale height * sin beta) • conjugate rotation (circle (positionAngle center beta label)),
          sin (arctan height))) := by
  change coordinates dim (PhysicalChamberOrbitChords.placed rotation axis _) = _
  rw [PhysicalChamberOrbitChords.placed_blocks, LinearIsometryEquiv.apply_symm_apply, position_section]
  change WithLp.toLp 2 ((scale _ * cos beta) • axis, WithLp.toLp 2 (conjugate rotation
    (plane ((scale _ * sin beta) * cos _) ((scale _ * sin beta) * sin _)), _)) = _
  rw [plane_scale, rotate_scale, smul_smul] <;> rfl

theorem source_blocks {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    PhysicalSignedTube.sourceSample rotation axis beta label = (split dim 5).symm
      (WithLp.toLp 2 (cos beta • axis, frame.symm (sin beta • conjugate rotation (circle label)))) := by
  rw [PhysicalSignedTube.sourceSample, source_matrix, rotate_scale] <;> rfl

end Cartan.FoldedBasePositionCoordinates
