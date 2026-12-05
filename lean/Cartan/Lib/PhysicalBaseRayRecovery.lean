import Cartan.Lib.FoldedBindingAmbient
import Cartan.Lib.PhysicalSignedTube

noncomputable section

open Real
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.PhysicalBaseRayRecovery

open FoldedBindingMatrix FoldedBindingAmbient

abbrev RayBlocks (dim : ℕ) := Vec dim × Vec 5 × ℝ

def rayLength (height : ℝ) := √(1 + height ^ 2)

def normalize {dim : ℕ} (raw : RayBlocks dim) : RayBlocks dim := (rayLength raw.2.2)⁻¹ • raw

def unscale {dim : ℕ} (point : RayBlocks dim) : RayBlocks dim := (√(1 - point.2.2 ^ 2))⁻¹ • point

theorem rayLength_pos (height : ℝ) : 0 < rayLength height := by unfold rayLength; positivity

theorem horizontal_sq (height : ℝ) : 1 - ((rayLength height)⁻¹ * height) ^ 2 =
    ((rayLength height)⁻¹) ^ 2 := by
  have positive := rayLength_pos height
  have square : (rayLength height) ^ 2 = 1 + height ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [positive.ne']
  linarith only [square]

theorem unscale_normalize {dim : ℕ} (raw : RayBlocks dim) : unscale (normalize raw) = raw := by
  let scale := rayLength raw.2.2
  change (√(1 - (scale⁻¹ * raw.2.2) ^ 2))⁻¹ • (scale⁻¹ • raw) = _
  rw [horizontal_sq, Real.sqrt_sq (inv_nonneg.mpr (rayLength_pos _).le), inv_inv, smul_inv_smul₀ (rayLength_pos _).ne']

theorem unscale_smooth {dim : ℕ} (raw : RayBlocks dim) :
    ContDiffAt ℝ ∞ unscale (normalize raw) := by
  have positive : 0 < 1 - (normalize raw).2.2 ^ 2 := by
    change 0 < 1 - ((rayLength raw.2.2)⁻¹ * raw.2.2) ^ 2
    rw [horizontal_sq]; exact pow_pos (inv_pos.mpr (rayLength_pos _)) _
  have root := (Real.sqrt_pos.mpr positive).ne'
  unfold unscale
  fun_prop (disch := first | exact positive.ne' | exact root)

def sampleHeight (center : PhysicalCenter) (beta label : ℝ) :=
  sin beta ^ 3 * sin (3 * label) * radialRowAt center.baseStretch center.base.height (sin beta ^ 2)

def sampleAngle (center : PhysicalCenter) (beta label : ℝ) :=
  label + arctan (sin (3 * label) * cos (3 * label) *
    turnField center.baseStretch center.turnStretch center.base (sin beta ^ 2) (sin (3 * label) ^ 2))

def rawBlocks {dim : ℕ} (center : PhysicalCenter) (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    RayBlocks dim := (cos beta • axis, plane rotation
      (sin beta * cos (sampleAngle center beta label), sin beta * sin (sampleAngle center beta label)),
      sampleHeight center beta label)

theorem frame_ray (center : PhysicalCenter) (beta label : ℝ) :
    let height := sampleHeight center beta label
    let angle := sampleAngle center beta label
    (physicalFrame center beta label).1 = (rayLength height)⁻¹ •
      (!₂[sin beta * cos angle, sin beta * sin angle, cos beta, height] : Vec 4) := by
  let height := sampleHeight center beta label
  let angle := sampleAngle center beta label
  let ray : Vec 4 := !₂[sin beta, 0, cos beta, height]
  have length_eq : ‖ray‖ = rayLength height := by
    apply (sq_eq_sq₀ (norm_nonneg _) (rayLength_pos height).le).mp
    rw [FoldedSlice.norm4_sq, rayLength, Real.sq_sqrt (by positivity)]
    simp [ray]
  change rotateSection angle (‖ray‖⁻¹ • ray) = (rayLength height)⁻¹ • _
  rw [length_eq]
  ext index
  fin_cases index <;> simp [rotateSection, ray, PiLp.smul_apply, height, angle] <;> ring

theorem target_on_meridian {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (sample : Vec 4) :
    targetCoords dim (act rotation 1 (Folded.meridianPoint axis sample)) =
      (sample 2 • axis, plane rotation (sample 0, sample 1), sample 3) := by
  change ((coordinates dim (act rotation 1 (Folded.meridianPoint axis sample))).fst,
    frame.symm (coordinates dim (act rotation 1 (Folded.meridianPoint axis sample))).snd.fst,
    (coordinates dim (act rotation 1 (Folded.meridianPoint axis sample))).snd.snd) = _
  rw [Polar.coordinates_act]
  simp only [Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply,
    show (↑(1 : Matrix.orthogonalGroup (Fin dim) ℝ) : Matrix (Fin dim) (Fin dim) ℝ) = 1 from rfl, Matrix.one_mulVec]
  rfl

theorem target_sample {dim : ℕ} (center : PhysicalCenter) (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    targetCoords dim (act rotation 1 (Folded.meridianPoint axis (physicalFrame center beta label).1)) =
      normalize (rawBlocks center rotation axis beta label) := by
  rw [target_on_meridian, frame_ray]
  let scale := (rayLength (sampleHeight center beta label))⁻¹
  let angle := sampleAngle center beta label
  apply Prod.ext
  · change (scale * cos beta) • axis = scale • cos beta • axis
    rw [smul_smul]
  · apply Prod.ext
    · change plane rotation (scale * (sin beta * cos angle), scale * (sin beta * sin angle)) =
        scale • plane rotation (sin beta * cos angle, sin beta * sin angle)
      exact (plane rotation).map_smul scale (sin beta * cos angle, sin beta * sin angle)
    · rfl

theorem source_sample {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    sourceCoords dim (PhysicalSignedTube.sourceSample rotation axis beta label) =
      (cos beta • axis, plane rotation (sin beta * cos label, sin beta * sin label)) := by
  change (((split dim 5) _).fst, ((split dim 5) _).snd) = _
  unfold PhysicalSignedTube.sourceSample
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

end Cartan.PhysicalBaseRayRecovery
