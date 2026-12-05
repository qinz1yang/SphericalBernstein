import Cartan.Lib.FittedSquareLevels
import Cartan.Lib.ClampedSplineSmoothing

noncomputable section

open Set

namespace Cartan.FittedSquareModel

open FoldedSlice FittedSquareLevels

def extendedAngle (data : MovingData) (param radial sine : ℝ) :=
  let value := native splineScale radial
  seedAngle firstScale secondScale data.seed radial sine + (√value)^3 *
    ∑ band : Fin 96, legendre (2*band.val+1) sine * ∑ index : Fin 525,
      ClampedSplineExtension.extension 511 13 index.val value * (fitControl data.profile band index param).re

def rayWeight (data : MovingData) (param radial label : ℝ) :=
  let sine := Real.sin (3*label)
  Real.cos (extendedAngle data param radial sine) /
    √(baseFactors firstScale secondScale data.base radial (sine^2)).1

def normalWeight (data : MovingData) (param radial label : ℝ) :=
  let sine := Real.sin (3*label)
  Real.sin (extendedAngle data param radial sine) /
    √(baseFactors firstScale secondScale data.base radial (sine^2)).2.1

def axialFactor (data : MovingData) (param radial label : ℝ) :=
  let sine := Real.sin (3*label)
  rayWeight data param radial label + normalWeight data param radial label * (√radial)^3 * sine *
    (baseFactors firstScale secondScale data.base radial (sine^2)).2.2

def level (data : MovingData) (param radial label : ℝ) := (1-radial) * (axialFactor data param radial label)^2

def raw (data : MovingData) (param radial label : ℝ) : Vec 3 :=
  let sine := Real.sin (3*label)
  let cosine := Real.cos (3*label)
  let height := heightAt data.base radial
  let tangent := tangentAt data.base radial (sine^2)
  let slope := slopeAt data.base radial (sine^2)
  let turn := label + Real.arctan (sine * cosine * turning data.base radial (sine^2))
  let left := rayWeight data param radial label
  let right := normalWeight data param radial label
  let along := left * √radial + right * (radial * sine * (-radial * height * tangent + (1-radial) * slope))
  let across := right * (-3 * radial * cosine * height)
  !₂[Real.cos turn * along - Real.sin turn * across, Real.sin turn * along + Real.cos turn * across,
    left * (√radial)^3 * sine * height + right * tangent]

theorem stretch_positive {scale radial : ℝ} (hs : 0 < scale) (hr : radial ∈ Icc (0 : ℝ) 1) :
    0 < stretch scale radial := by
  unfold stretch
  rcases eq_or_lt_of_le hr.1 with zero | pos
  · simp [← zero, hs]
  · nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hr.2)]

theorem native_mem {scale radial : ℝ} (hs : 0 < scale) (hr : radial ∈ Icc (0 : ℝ) 1) :
    native scale radial ∈ Icc (0 : ℝ) 1 := by
  have pos := stretch_positive hs hr
  refine ⟨div_nonneg hr.1 pos.le, (div_le_one pos).2 ?_⟩
  unfold stretch
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hr.2)]

theorem extendedAngle_eq (data : MovingData) (param sine : ℝ) {radial : ℝ}
    (hr : radial ∈ Icc (0 : ℝ) 1) : extendedAngle data param radial sine =
    (normalAngle data.seed data.profile param radial sine).re := by
  have mem := native_mem (by norm_num [splineScale] : 0 < splineScale) hr
  simp only [extendedAngle, normalAngle, ClampedSplineExtension.extension_eq _ mem, fitControl_real,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.ofReal_re]

theorem axialFactor_eq (data : MovingData) (param label : ℝ) {radial : ℝ}
    (hr : radial ∈ Icc (0 : ℝ) 1) : axialFactor data param radial label = axialScale data param radial label := by
  simp only [axialFactor, axialScale, rayWeight, normalWeight, extendedAngle_eq data param _ hr]
  ring

theorem level_eq (data : MovingData) (param label : ℝ) {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) :
    level data param radial label = targetSq data param radial label := by
  rw [level, targetSq, axialFactor_eq data param label hr]

theorem raw_eq (data : MovingData) (param label : ℝ) {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) :
    raw data param radial label = nonaxial (compactPoint data param (betaAt radial) label) := by
  let beta := betaAt radial
  have hs : Real.sin beta = √radial := sin_betaAt hr
  have hsquare : Real.sin beta ^ 2 = radial := by rw [hs, Real.sq_sqrt hr.1]
  have hn := congrArg Real.sqrt (baseNormal_norm_sq data.base beta label)
  have hb := congrArg Real.sqrt (baseRay_norm_sq data.base beta label)
  rw [Real.sqrt_sq (norm_nonneg _), hsquare] at hn hb
  change raw data param radial label = nonaxial (compactPoint data param beta label)
  rw [compactPoint_eq]
  simp only [frame_eq, hsquare, direction, hb, hn]
  ext index
  fin_cases index <;>
    simp [raw, rayWeight, normalWeight, extendedAngle_eq data param _ hr, nonaxial, PiLp.add_apply,
      PiLp.smul_apply, rotateSection, rotAngle, baseRay, rayVec, baseNormal, normalVec, hs, Real.sq_sqrt hr.1] <;> ring

theorem fitted_model (data : MovingData) (param label : ℝ) {square : ℝ}
    (tube : Folded.BufferedTube data param) (mem : square ∈ Ico (0 : ℝ) 1) :
    FoldedSquareTube.fittedPoints data param square label = direction (raw data param
      (squareRoot data param square label) label) := by
  have hr := (squareRoot_spec tube mem label).1
  rw [raw_eq data param label ⟨hr.1.le, hr.2⟩, fitted_at_root]

end Cartan.FittedSquareModel
