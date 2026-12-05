import Cartan.Lib.PhysicalFoldedTurnFactor
import Cartan.Lib.FoldedBindingFrame

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.PhysicalBaseInvariantRay

open FoldedBindingFrame

def turnFactor (center : PhysicalCenter) (pos : ℝ × ℝ) :=
  PhysicalFoldedTurnFactor.factor center.baseStretch center.turnStretch center.base (squarePos pos)

def amplitude (center : PhysicalCenter) (pos : ℝ × ℝ) :=
  (√(1 + pos.2 ^ 2 * (pos.1 ^ 3 - pos.2 ^ 2) * turnFactor center pos ^ 2))⁻¹

def ordinate (center : PhysicalCenter) (pos : ℝ × ℝ) :=
  pos.2 * radialRowAt center.baseStretch center.base.height pos.1

def rawCoefficients (center : PhysicalCenter) (pos : ℝ × ℝ) : Vec 4 :=
  !₂[(1 - pos.2 ^ 2 * turnFactor center pos) * amplitude center pos,
    pos.1 * pos.2 * turnFactor center pos * amplitude center pos, 1, ordinate center pos]

def coefficients (center : PhysicalCenter) (pos : ℝ × ℝ) : Vec 4 :=
  (√(1 + ordinate center pos ^ 2))⁻¹ • rawCoefficients center pos

theorem coefficients_regular (center : PhysicalCenter) (first_pos : 0 < center.baseStretch)
    (second_pos : 0 < center.turnStretch) (pos : ℝ × ℝ) (radial : pos.1 ∈ Icc 0 1)
    (cubic : pos.2 ^ 2 ≤ pos.1 ^ 3) : ContDiffAt ℝ ∞ (coefficients center) pos := by
  have first : 0 < (center.baseStretch : ℝ) := by exact_mod_cast first_pos
  have second : 0 < (center.turnStretch : ℝ) := by exact_mod_cast second_pos
  have turn : ContDiffAt ℝ ∞ (turnFactor center) pos :=
    (PhysicalFoldedTurnFactor.factor_regular first second center.base (squarePos pos) radial).comp pos
      (show ContDiffAt ℝ ∞ squarePos pos by unfold squarePos; fun_prop)
  have row := PhysicalFoldedTurnFactor.row_regular first radial center.base.height
  have height : ContDiffAt ℝ ∞ (ordinate center) pos := by unfold ordinate; fun_prop
  have gap := sub_nonneg.mpr cubic
  have denom : 0 < 1 + pos.2 ^ 2 * (pos.1 ^ 3 - pos.2 ^ 2) * turnFactor center pos ^ 2 := by positivity
  have denRegular : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ =>
      1 + arg.2 ^ 2 * (arg.1 ^ 3 - arg.2 ^ 2) * turnFactor center arg ^ 2) pos := by fun_prop
  have amp : ContDiffAt ℝ ∞ (amplitude center) pos := by
    exact (denRegular.sqrt denom.ne').inv (Real.sqrt_pos.mpr denom).ne'
  have raw : ContDiffAt ℝ ∞ (rawCoefficients center) pos := by
    unfold rawCoefficients
    apply MovingFoldedFrameSmooth.vec4 <;> fun_prop
  have len : 0 < 1 + ordinate center pos ^ 2 := by positivity
  have lenRegular : ContDiffAt ℝ ∞ (fun arg => 1 + ordinate center arg ^ 2) pos := by fun_prop
  exact ((lenRegular.sqrt len.ne').inv (Real.sqrt_pos.mpr len).ne').smul raw

theorem regular_at_parameters (center : PhysicalCenter) (first_pos : 0 < center.baseStretch)
    (second_pos : 0 < center.turnStretch) (beta label : ℝ) :
    ContDiffAt ℝ ∞ (coefficients center) (parameters beta label) := by
  apply coefficients_regular center first_pos second_pos
  · exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  · dsimp [parameters]
    nlinarith only [mul_nonneg (sq_nonneg (Real.sin beta ^ 3)) (sub_nonneg.mpr (Real.sin_sq_le_one (3 * label)))]

def turnAngle (center : PhysicalCenter) (beta label : ℝ) :=
  Real.arctan (Real.sin (3 * label) * Real.cos (3 * label) *
    turnField center.baseStretch center.turnStretch center.base (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2))

def straightRay (center : PhysicalCenter) (beta label : ℝ) :=
  FoldedSlice.rayVec (Real.sin beta) (Real.cos beta) (Real.sin (3 * label))
    (radialRowAt center.baseStretch center.base.height (Real.sin beta ^ 2))

private theorem turn_trig (center : PhysicalCenter) (beta label : ℝ) :
    let pos := parameters beta label
    Real.cos (turnAngle center beta label) = amplitude center pos ∧
      Real.sin (turnAngle center beta label) = Real.sin (3 * label) * Real.cos (3 * label) *
        (Real.sin beta ^ 2) ^ 3 * turnFactor center pos * amplitude center pos := by
  dsimp only
  have square : squarePos (parameters beta label) =
      (Real.sin beta ^ 2, (Real.sin beta ^ 2) ^ 3 * Real.sin (3 * label) ^ 2) := by
    apply Prod.ext <;> dsimp [parameters, squarePos] <;> ring
  rw [turnAngle, PhysicalFoldedTurnFactor.turn_eq, ← square]
  rw [← turnFactor, Real.cos_arctan, Real.sin_arctan]
  have sqeq : (Real.sin (3 * label) * Real.cos (3 * label) *
      ((Real.sin beta ^ 2) ^ 3 * turnFactor center (parameters beta label))) ^ 2 =
      (parameters beta label).2 ^ 2 * ((parameters beta label).1 ^ 3 - (parameters beta label).2 ^ 2) *
        turnFactor center (parameters beta label) ^ 2 := by
    generalize turnFactor center (parameters beta label) = coeff
    dsimp [parameters]
    linear_combination (Real.sin beta) ^ 12 * Real.sin (3 * label) ^ 2 * coeff ^ 2 * Real.sin_sq_add_cos_sq (3 * label)
  rw [sqeq]
  unfold amplitude
  constructor <;> ring

theorem raw_meridian (center : PhysicalCenter) (beta label : ℝ) :
    meridian beta label (rawCoefficients center (parameters beta label)) =
      rotateSection (label + turnAngle center beta label) (straightRay center beta label) := by
  rw [rotate_add, meridian]
  apply congrArg (rotateSection label)
  ext index
  fin_cases index <;> simp [rawCoefficients, rotateSection, straightRay, FoldedSlice.rayVec,
    (turn_trig center beta label).1, (turn_trig center beta label).2, ordinate, parameters] <;> ring

theorem straightRay_norm (center : PhysicalCenter) (beta label : ℝ) :
    ‖straightRay center beta label‖ = √(1 + ordinate center (parameters beta label) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (straightRay center beta label))]
  congr 1
  rw [FoldedSlice.norm4_sq]
  simp [straightRay, FoldedSlice.rayVec, ordinate, parameters]

theorem position_sample (center : PhysicalCenter) (beta label : ℝ) :
    meridian beta label (coefficients center (parameters beta label)) = (physicalFrame center beta label).1 := by
  rw [coefficients, meridian_smul, raw_meridian, ← rotate_smul, ← straightRay_norm]
  rfl

theorem position_unit (center : PhysicalCenter) (beta label : ℝ) : ‖(physicalFrame center beta label).1‖ = 1 := by
  change ‖rotateSection (label + turnAngle center beta label) (direction (straightRay center beta label))‖ = 1
  have nonzero : straightRay center beta label ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [straightRay_norm]
    positivity
  rw [FoldedSlice.rotate_norm]
  simp [direction, norm_smul, nonzero]

end Cartan.PhysicalBaseInvariantRay
