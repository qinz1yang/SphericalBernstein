import Cartan.Lib.FoldedBindingMatrix

noncomputable section

open Real

namespace Cartan.PhysicalBaseQuadraticRecovery

open FoldedBindingMatrix

def determinant (radial cubic direct bend : ℝ) :=
  direct ^ 3 - 3 * direct * bend ^ 2 * radial - 2 * bend ^ 3 * cubic

def mix (direct bend : ℝ) (input : Vec 5) := direct • input + bend • FoldedBindingMatrix.quadratic input

def unmix (radial direct bend gap : ℝ) (image : Vec 5) :=
  gap⁻¹ • ((direct ^ 2 - bend ^ 2 * radial) • image - bend • FoldedBindingMatrix.quadratic image)

theorem mix_plane (rotation : Rotation) (direct bend first second : ℝ) :
    mix direct bend (plane rotation (first, second)) = plane rotation
      (direct * first + bend * (2 * first * second), direct * second + bend * (first ^ 2 - second ^ 2)) := by
  rw [mix, quadratic_plane, ← map_smul, ← map_smul, ← map_add]
  rfl

theorem unmix_plane (rotation : Rotation) (direct bend first second radial cubic gap : ℝ)
    (radial_eq : radial = first ^ 2 + second ^ 2)
    (cubic_eq : cubic = 3 * first ^ 2 * second - second ^ 3)
    (gap_eq : gap = determinant radial cubic direct bend) (nonzero : gap ≠ 0) :
    unmix radial direct bend gap (mix direct bend (plane rotation (first, second))) =
      plane rotation (first, second) := by
  let image := mix direct bend (plane rotation (first, second))
  have numerator : (direct ^ 2 - bend ^ 2 * radial) • image - bend • FoldedBindingMatrix.quadratic image =
      gap • plane rotation (first, second) := by
    dsimp only [image]
    rw [mix_plane, quadratic_plane]
    simp only [← (plane rotation).map_smul, ← (plane rotation).map_sub]
    apply congrArg (plane rotation)
    apply Prod.ext <;> simp [gap_eq, determinant, radial_eq, cubic_eq] <;> ring
  change gap⁻¹ • ((direct ^ 2 - bend ^ 2 * radial) • image - bend • FoldedBindingMatrix.quadratic image) = _
  rw [numerator, inv_smul_smul₀ nonzero]

theorem unmix_angle (rotation : Rotation) (direct bend radius label gap : ℝ)
    (gap_eq : gap = determinant (radius ^ 2) (radius ^ 3 * sin (3 * label)) direct bend)
    (nonzero : gap ≠ 0) :
    unmix (radius ^ 2) direct bend gap (mix direct bend
      (plane rotation (radius * cos label, radius * sin label))) =
      plane rotation (radius * cos label, radius * sin label) := by
  apply unmix_plane (cubic := radius ^ 3 * sin (3 * label)) (gap_eq := gap_eq) (nonzero := nonzero)
  · linear_combination -radius ^ 2 * sin_sq_add_cos_sq label
  · rw [sin_three_mul]
    linear_combination -3 * radius ^ 3 * sin label * sin_sq_add_cos_sq label

theorem mix_angle (rotation : Rotation) (radius label coeff : ℝ) :
    let wave := sin (3 * label)
    let cubic := radius ^ 3 * wave
    let twist := wave * cos (3 * label) * ((radius ^ 2) ^ 3 * coeff)
    mix (1 - cubic ^ 2 * coeff) (radius ^ 2 * cubic * coeff)
      (plane rotation (radius * cos label, radius * sin label)) =
      plane rotation (radius * (cos label - sin label * twist), radius * (sin label + cos label * twist)) := by
  dsimp only
  rw [mix_plane]
  apply congrArg (plane rotation)
  have firstTrig : 2 * cos label * sin label = cos label * sin (3 * label) - sin label * cos (3 * label) := by
    have identity := sin_sub (3 * label) label
    rw [show 3 * label - label = 2 * label by ring, sin_two_mul] at identity
    linarith only [identity]
  have secondTrig : cos label ^ 2 - sin label ^ 2 = sin label * sin (3 * label) + cos label * cos (3 * label) := by
    have identity := cos_sub (3 * label) label
    rw [show 3 * label - label = 2 * label by ring, cos_two_mul] at identity
    linarith [sin_sq_add_cos_sq label]
  apply Prod.ext <;> dsimp only
  · linear_combination radius ^ 7 * sin (3 * label) * coeff * firstTrig
  · linear_combination radius ^ 7 * sin (3 * label) * coeff * secondTrig

theorem turned_plane (rotation : Rotation) (radius label coeff : ℝ) :
    let cubic := radius ^ 3 * sin (3 * label)
    let twist := sin (3 * label) * cos (3 * label) * ((radius ^ 2) ^ 3 * coeff)
    plane rotation (radius * cos (label + arctan twist), radius * sin (label + arctan twist)) =
      cos (arctan twist) • mix (1 - cubic ^ 2 * coeff) (radius ^ 2 * cubic * coeff)
        (plane rotation (radius * cos label, radius * sin label)) := by
  dsimp only
  rw [mix_angle, ← map_smul]
  apply congrArg (plane rotation)
  have angle (value : ℝ) : sin (arctan value) = value * cos (arctan value) := by
    rw [sin_arctan, cos_arctan]; ring
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_add, sin_add, angle] <;> ring

end Cartan.PhysicalBaseQuadraticRecovery
