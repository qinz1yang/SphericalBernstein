import Cartan.Defs

noncomputable section

open Manifold Set
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.Folded

abbrev BandRows := Fin 96 → ℝ → ℝ

def fittedRows (data : MovingData) (param : ℝ) : BandRows := fun band value =>
  ∑ index : Fin 525, basisSpline (spans := 512) index value *
    (fitControl data.profile band index param).re

def roundSection (data : MovingData) (rows : BandRows) : Field (Vec 4) := fun beta label =>
  let pair := foldedFrame firstScale secondScale data.base beta label
  let radial := Real.sin beta ^ 2
  let sine := Real.sin (3 * label)
  let value := native splineScale radial
  let angle := seedAngle firstScale secondScale data.seed radial sine + (√value) ^ 3 *
    ∑ band : Fin 96, legendre (2 * band.val + 1) sine * rows band value
  Real.cos angle • pair.1 + Real.sin angle • pair.2

def dilatedSection (param : ℝ) (sectionMap : Field (Vec 4)) : Field (Vec 4) := fun beta label =>
  let point := sectionMap beta label
  direction !₂[point 0, point 1, point 2 / √param, point 3]

def meridianPoint {dim : ℕ} (axis : Vec dim) (sample : Vec 4) : Vec (dim + 6) :=
  (coordinates dim).symm <| WithLp.toLp 2 (sample 2 • axis,
    WithLp.toLp 2 (frame !₂[sample 0, sample 1, 0, 0, 0], sample 3))

def meridianOrbit (dim : ℕ) (sample : Vec 4) : Set (Sphere (dim + 5)) :=
  {point | ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ∃ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    point.val = act rotation 1 (meridianPoint axis sample)}

def orbitImage (dim : ℕ) (physical : Field (Vec 4)) : Set (Sphere (dim + 5)) :=
  {point | ∃ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∃ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
    point ∈ meridianOrbit dim (physical beta label)}

def sectionBeta (sectionMap : Field (Vec 4)) (logq label : ℝ) : ℝ :=
  let square := Real.exp (2 * logq)
  Real.arcsin (√(sInf {radial ∈ Icc (0 : ℝ) 1 |
    (sectionMap (Real.arcsin (√radial)) label 2) ^ 2 = square / (1 + square)}))

def sectionSlice (sectionMap : Field (Vec 4)) : Field (Vec 3) := fun logq label =>
  let point := sectionMap (sectionBeta sectionMap logq label) label
  direction !₂[point 0, point 1, point 3]

def volumeError {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (axis : Vec dim) (coord : Coords 6) : ℝ :=
  let beta := sectionBeta sectionMap (coord 0) (coord 1)
  let physical := dilatedSection param sectionMap
  let center := physical beta (coord 1)
  let radius := √(1 - center 2 ^ 2)
  let points := sectionSlice sectionMap
  let point := parallelSlice points (coord 0) (coord 1) (coord 2)
  let slice := measureSlice points param (coord 0) (coord 1)
  let ratio := ∏ index : Fin 4, (Real.cos (coord 2) - slice.curv index * Real.sin (coord 2))
  let sample := meridianPoint axis !₂[radius * point 0, radius * point 1, center 2, radius * point 2]
  radius * (ratio * force sample - (physicalGeometry dim physical beta (coord 1)).trace)

def preparedCenter (data : MovingData) (dim : ℕ) (tolerance : ℝ) (rows : BandRows)
    (force : Vec (dim + 6) → ℝ) : Prop :=
  let param := 3 / ((dim : ℝ) - 1)
  let original := fittedRows data param
  let collar := clampedKnot 512 14 / 2
  (∀ band, ContDiff ℝ ∞ (rows band) ∧
      (∀ value ∈ Icc (0 : ℝ) 1, value ≤ collar ∨ 1 - collar ≤ value → rows band value = original band value) ∧
      ∀ order : ℕ, order ≤ 6 → ∀ value ∈ Ioo (0 : ℝ) 1,
        |iteratedDeriv order (rows band) value - iteratedDeriv order (original band) value| < tolerance) ∧
    let sectionMap := roundSection data rows
    let surface := orbitImage dim (dilatedSection param sectionMap)
    (∃ embedding : Sphere (dim + 4) → Sphere (dim + 5),
      IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) ∞ embedding ∧ range embedding = surface) ∧
    invariant surface ∧ exchangesSides surface ∧
    ContDiff ℝ ∞ force ∧
      (∀ rotation orthogonal point, force (act rotation orthogonal point) = force point) ∧
      (∀ point, force (reflection dim point) = -force point) ∧
      ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ logq label height : ℝ,
        label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| ≤ 1 / 2 ^ 22 →
        let err := volumeError param sectionMap force axis
        let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
        err ![logq, label, 0, 0, 0, 0] = 0 ∧ |err coord| < tolerance ∧
        quadratic (tubeMetric (sectionSlice sectionMap) param coord)⁻¹ (coordinateDeriv err coord) < tolerance ^ 2

def smoothCenters (data : MovingData) (dim : ℕ) : Prop :=
  ∀ tolerance : ℝ, 0 < tolerance → ∃ rows force, preparedCenter data dim tolerance rows force

end Cartan.Folded
