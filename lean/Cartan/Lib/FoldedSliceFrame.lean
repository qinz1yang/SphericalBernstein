import Cartan.Lib.FoldedSliceParity

noncomputable section

open scoped InnerProductSpace

namespace Cartan.FoldedSlice

def heightAt (base : FoldedBase) := radialRowAt firstScale base.height

def turning (base : FoldedBase) := turnField firstScale secondScale base

def gain (base : FoldedBase) (radial square : ℝ) :=
  (1 + square * (1 - square) * turning base radial square ^ 2)⁻¹

def tangentAt (base : FoldedBase) (radial square : ℝ) :=
  1 + gain base radial square * (3 * (1 - 2 * square) * turning base radial square +
    6 * (square * (1 - square)) * deriv (turning base radial) square)

def slopeAt (base : FoldedBase) (radial square : ℝ) :=
  -(3 * heightAt base radial + 2 * radial * deriv (heightAt base) radial) * tangentAt base radial square +
    6 * radial * (1 - square) * deriv (fun value => turning base value square) radial *
      heightAt base radial * gain base radial square

def rayVec (radius axial sine height : ℝ) : Vec 4 := !₂[radius, 0, axial, radius^3 * sine * height]

def normalVec (radius axial sine cosine height tangent slope : ℝ) : Vec 4 :=
  !₂[radius^2 * sine * (-(radius^2) * height * tangent + (1 - radius^2) * slope),
    -3 * radius^2 * cosine * height, axial * radius^3 * sine * (-height * tangent - slope), tangent]

def rotAngle (base : FoldedBase) (beta label : ℝ) := label +
  Real.arctan (Real.sin (3 * label) * Real.cos (3 * label) *
    turning base (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2))

def baseRay (base : FoldedBase) (beta label : ℝ) := rayVec (Real.sin beta) (Real.cos beta)
  (Real.sin (3 * label)) (heightAt base (Real.sin beta ^ 2))

def baseNormal (base : FoldedBase) (beta label : ℝ) :=
  let radial := Real.sin beta ^ 2
  let sine := Real.sin (3 * label)
  normalVec (Real.sin beta) (Real.cos beta) sine (Real.cos (3 * label)) (heightAt base radial)
    (tangentAt base radial (sine^2)) (slopeAt base radial (sine^2))

theorem frame_eq (base : FoldedBase) (beta label : ℝ) : foldedFrame firstScale secondScale base beta label =
    (rotateSection (rotAngle base beta label) (direction (baseRay base beta label)),
     rotateSection (rotAngle base beta label) (direction (baseNormal base beta label))) := rfl

theorem compactPoint_eq (data : MovingData) (param beta label : ℝ) : compactPoint data param beta label =
    let angle := (normalAngle data.seed data.profile (param : ℂ) (Real.sin beta ^ 2) (Real.sin (3*label))).re
    let frame := foldedFrame firstScale secondScale data.base beta label
    Real.cos angle • frame.1 + Real.sin angle • frame.2 := by
  let ang := normalAngle data.seed data.profile param (Real.sin beta ^ 2) (Real.sin (3*label))
  have realAng : (ang.re : ℂ) = ang := normalAngle_real ..
  have hc : Complex.cos ang = (Real.cos ang.re : ℂ) := (congrArg Complex.cos realAng).symm.trans (Complex.ofReal_cos _).symm
  have hs : Complex.sin ang = (Real.sin ang.re : ℂ) := (congrArg Complex.sin realAng).symm.trans (Complex.ofReal_sin _).symm
  ext slot
  change (((_ : ℝ) : ℂ) * Complex.cos ang + ((_ : ℝ) : ℂ) * Complex.sin ang).re = _
  simp only [hc, hs, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem inner4 (first last : Vec 4) : ⟪first,last⟫_ℝ = first 0 * last 0 + first 1 * last 1 +
    first 2 * last 2 + first 3 * last 3 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]; ring

theorem norm4_sq (vec : Vec 4) : ‖vec‖ ^ 2 = vec 0 ^ 2 + vec 1 ^ 2 + vec 2 ^ 2 + vec 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner4]; ring

theorem rotate_inner (angle : ℝ) (first last : Vec 4) :
    ⟪rotateSection angle first, rotateSection angle last⟫_ℝ = ⟪first,last⟫_ℝ := by
  simp [inner4, rotateSection]
  linear_combination (first 0 * last 0 + first 1 * last 1) * Real.sin_sq_add_cos_sq angle

theorem rotate_norm (angle : ℝ) (vec : Vec 4) : ‖rotateSection angle vec‖ = ‖vec‖ := by
  have hh := rotate_inner angle vec vec
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg vec, norm_nonneg (rotateSection angle vec)]

private theorem cosine_sq (angle : ℝ) : Real.cos angle ^ 2 = 1 - Real.sin angle ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq angle]

theorem baseRay_norm_sq (base : FoldedBase) (beta label : ℝ) : ‖baseRay base beta label‖ ^ 2 =
    (baseFactors firstScale secondScale base (Real.sin beta ^ 2) (Real.sin (3*label)^2)).1 := by
  rw [norm4_sq]
  dsimp only [baseRay, rayVec, Matrix.cons_val, WithLp.ofLp_toLp, baseFactors, heightAt]
  rw [cosine_sq]; ring

theorem baseNormal_norm_sq (base : FoldedBase) (beta label : ℝ) : ‖baseNormal base beta label‖ ^ 2 =
    (baseFactors firstScale secondScale base (Real.sin beta ^ 2) (Real.sin (3*label)^2)).2.1 := by
  let radial := Real.sin beta ^ 2
  let sine := Real.sin (3*label)
  let height := heightAt base radial
  let tangent := tangentAt base radial (sine ^ 2)
  let slope := slopeAt base radial (sine ^ 2)
  change ‖normalVec (Real.sin beta) (Real.cos beta) sine (Real.cos (3*label)) height tangent slope‖ ^ 2 =
    (1 + radial ^ 3 * sine ^ 2 * height ^ 2) * tangent ^ 2 +
      radial ^ 2 * ((1 - radial) * sine ^ 2 * slope ^ 2 + 9 * (1-sine^2)*height^2)
  simp [norm4_sq, normalVec, mul_pow, cosine_sq, radial, sine]; ring

theorem base_inner (base : FoldedBase) (beta label : ℝ) :
    ⟪baseRay base beta label, baseNormal base beta label⟫_ℝ = 0 := by
  simp [inner4, baseRay, baseNormal, rayVec, normalVec]
  linear_combination (Real.sin beta ^ 3 * Real.sin (3*label) *
    (-(heightAt base (Real.sin beta ^ 2)) * tangentAt base (Real.sin beta ^ 2) (Real.sin (3*label)^2) -
      slopeAt base (Real.sin beta ^ 2) (Real.sin (3*label)^2))) * Real.sin_sq_add_cos_sq beta

theorem baseRay_ne_zero (base : FoldedBase) (beta label : ℝ) : baseRay base beta label ≠ 0 := by
  intro eq
  have h := baseRay_norm_sq base beta label
  rw [eq, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  change 0 = 1 + (Real.sin beta ^ 2)^3 * Real.sin (3*label)^2 * _ ^ 2 at h
  have pos : 0 < 1 + (Real.sin beta ^ 2)^3 * Real.sin (3*label)^2 * (heightAt base (Real.sin beta^2))^2 := by positivity
  exact pos.ne h

theorem compactPoint_norm (data : MovingData) (param beta label : ℝ)
    (hn : baseNormal data.base beta label ≠ 0) : ‖compactPoint data param beta label‖ = 1 := by
  let angle := (normalAngle data.seed data.profile param (Real.sin beta ^ 2) (Real.sin (3*label))).re
  have hsq : ‖compactPoint data param beta label‖ ^ 2 = 1 := by
    rw [compactPoint_eq]; dsimp only; rw [frame_eq, norm_add_sq_real]
    simp [rotate_norm, rotate_inner, direction, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), base_inner, hn, baseRay_ne_zero,
      sq_abs, add_comm, Real.sin_sq_add_cos_sq, mul_pow]
  nlinarith [norm_nonneg (compactPoint data param beta label)]

theorem compactPoint_axial (data : MovingData) (param beta label : ℝ) (hr : 0 ≤ Real.sin beta) :
    compactPoint data param beta label 2 = Real.cos beta * axialScale data param (Real.sin beta ^ 2) label := by
  have rayNorm := congrArg Real.sqrt (baseRay_norm_sq data.base beta label)
  have normalNorm := congrArg Real.sqrt (baseNormal_norm_sq data.base beta label)
  rw [Real.sqrt_sq (norm_nonneg _)] at rayNorm normalNorm
  rw [compactPoint_eq]; dsimp only; rw [frame_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotateSection, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_succ, direction, WithLp.ofLp_toLp, rayNorm, normalNorm,
    axialScale, Real.sqrt_sq hr]
  change _ * ((Real.sqrt _)⁻¹ * Real.cos beta) +
    _ * ((Real.sqrt _)⁻¹ * (Real.cos beta * _ * _ * (-heightAt _ _ * tangentAt _ _ _ - slopeAt _ _ _))) = _
  change _ = Real.cos beta * (_ / _ + _ * _ * _ * (-heightAt _ _ * tangentAt _ _ _ - slopeAt _ _ _) / _)
  ring

end Cartan.FoldedSlice
