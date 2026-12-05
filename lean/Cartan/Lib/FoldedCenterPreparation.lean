import Cartan.Lib.FoldedSmoothCenters

noncomputable section

open Set Manifold Filter
open scoped ContDiff Manifold Topology

namespace Cartan.FoldedCenterPreparation

open Folded

def SmoothCapRows (original rows : BandRows) : Prop :=
  let collar := clampedKnot 512 14 / 2
  ∀ band, ContDiff ℝ ∞ (rows band) ∧ ∀ value ∈ Icc (0 : ℝ) 1,
    value ≤ collar ∨ 1 - collar ≤ value → rows band value = original band value

def SixJetClose (original rows : BandRows) (bound : ℝ) : Prop :=
  ∀ band (order : ℕ), order ≤ 6 → ∀ value ∈ Ioo (0 : ℝ) 1,
    |iteratedDeriv order (rows band) value - iteratedDeriv order (original band) value| < bound

def sliceAtSquare (sectionMap : Field (Vec 4)) : Field (Vec 3) := fun square label =>
  let beta := Real.arcsin (√(sInf {radial ∈ Icc (0 : ℝ) 1 |
    (sectionMap (Real.arcsin (√radial)) label 2) ^ 2 = square}))
  let point := sectionMap beta label
  direction !₂[point 0, point 1, point 3]

structure SectionBuffer (sectionMap : Field (Vec 4)) : Prop where
  radial : ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
    let axial := fun radial => sectionMap (Real.arcsin (√radial)) label 2
    axial 0 = 1 ∧ axial 1 = 0 ∧ (∀ radial ∈ Ioo (0 : ℝ) 1, 0 < axial radial) ∧
      ∀ radial ∈ Icc (0 : ℝ) 1, derivWithin (fun arg => (axial arg) ^ 2) (Icc 0 1) radial < 0
  injective : ∀ square ∈ Ico (0 : ℝ) 1,
    InjOn (fun pair : ℝ × ℝ => parallelSlice (sliceAtSquare sectionMap) square pair.1 pair.2)
      (Icc (-(Real.pi / 6)) (Real.pi / 6) ×ˢ Icc (-(1 / 2 ^ 18 : ℝ)) (1 / 2 ^ 18))
  stretches : ∃ lower : ℝ, 0 < lower ∧ ∀ square ∈ Ico (0 : ℝ) 1,
    ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6), ∀ height : ℝ, |height| ≤ 1 / 2 ^ 18 →
      let parallel := fun angle => parallelSlice (sliceAtSquare sectionMap) square angle height
      lower ≤ ‖deriv parallel label‖ ∧ ∀ index : Fin 3,
        lower * sliceGap !₂[Real.cos label, Real.sin label, 0] index ≤ sliceGap (parallel label) index

def SphereImage (dim : ℕ) (surface : Set (Sphere (dim + 5))) : Prop :=
  ∃ embedding : Sphere (dim + 4) → Sphere (dim + 5),
    IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) ∞ embedding ∧ range embedding = surface

def SignedForce (dim : ℕ) (force : Vec (dim + 6) → ℝ) : Prop :=
  ContDiff ℝ ∞ force ∧ (∀ rotation orthogonal point, force (act rotation orthogonal point) = force point) ∧
    ∀ point, force (reflection dim point) = -force point

def bindingError {dim : ℕ} (param scale : ℝ) (sectionMap : Field (Vec 4))
    (force : Vec (dim + 6) → ℝ) (axis : Vec dim) (coord : Coords 6) : ℝ :=
  let radius := √(param / (param + Real.exp (2 * coord 0)))
  Real.smoothTransition (2 - radius / scale) * volumeError param sectionMap force axis coord

def DensityBounds {dim : ℕ} (param tolerance : ℝ) (sectionMap : Field (Vec 4))
    (error : Vec dim → Coords 6 → ℝ) : Prop :=
  ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ logq label height : ℝ,
    label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| ≤ 1 / 2 ^ 22 →
    let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
    error axis ![logq, label, 0, 0, 0, 0] = 0 ∧ |error axis coord| < tolerance ∧
      quadratic (tubeMetric (sectionSlice sectionMap) param coord)⁻¹
        (coordinateDeriv (error axis) coord) < tolerance ^ 2

def EqualTubeGerms {dim : ℕ} (first second : Vec dim → Coords 6 → ℝ) : Prop :=
  ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ logq label height : ℝ,
    label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| ≤ 1 / 2 ^ 22 →
    first axis =ᶠ[𝓝 (![logq, label, height, 0, 0, 0] : Coords 6)] second axis

theorem densityBounds_of_equalTubeGerms {dim : ℕ} {param tolerance : ℝ} {sectionMap : Field (Vec 4)}
    {first second : Vec dim → Coords 6 → ℝ} (agreement : EqualTubeGerms first second)
    (bounds : DensityBounds param tolerance sectionMap second) : DensityBounds param tolerance sectionMap first := by
  intro axis unitAxis logq label height interiorLabel heightBound
  let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
  have atHeight : first axis =ᶠ[𝓝 coord] second axis :=
    agreement axis unitAxis logq label height interiorLabel heightBound
  have atCenter := agreement axis unitAxis logq label 0 interiorLabel (by norm_num)
  have sameDeriv : coordinateDeriv (first axis) coord = coordinateDeriv (second axis) coord := by
    funext index
    have continuousLine : Continuous (Function.update coord index) :=
      continuous_const.update index continuous_id
    have lineLimit : Tendsto (Function.update coord index) (𝓝 (coord index)) (𝓝 coord) := by
      simpa using continuousLine.tendsto (coord index)
    exact (atHeight.comp_tendsto lineLimit).deriv_eq
  obtain ⟨zeroError, valueBound, derivativeBound⟩ := bounds axis unitAxis logq label height interiorLabel heightBound
  exact ⟨atCenter.eq_of_nhds.trans zeroError, atHeight.eq_of_nhds ▸ valueBound, sameDeriv ▸ derivativeBound⟩

end Cartan.FoldedCenterPreparation
