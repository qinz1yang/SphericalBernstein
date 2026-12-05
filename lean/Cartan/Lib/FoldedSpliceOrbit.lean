import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedBufferedTube

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace Cartan.FoldedSpliceOrbit

open Folded FoldedCenterPreparation

abbrev labels := Icc (-(Real.pi / 6)) (Real.pi / 6)
abbrev regularLabels := Ioo (0 : ℝ) (Real.pi / 6)
abbrev tubeWidth : ℝ := 1 / 2 ^ 18
abbrev innerWidth : ℝ := 1 / 2 ^ 20

def sourceSquare (sectionMap : Field (Vec 4)) (args : ℝ × ℝ) : ℝ :=
  sInf {radial ∈ Icc (0 : ℝ) 1 |
    (sectionMap (Real.arcsin (√radial)) (Real.arcsin args.2 / 3) 2) ^ 2 = args.1 / (1 + args.1)}

def physicalCenter (param : ℝ) (sectionMap : Field (Vec 4)) (logq label : ℝ) :=
  dilatedSection param sectionMap (sectionBeta sectionMap logq label) label

def radius (param slopeSq : ℝ) := √(param / (param + slopeSq))

abbrev profileDomain : Set (ℝ × ℝ) := Ici 0 ×ˢ Icc (-1) 1

structure RadialLaw (param : ℝ) (sectionMap : Field (Vec 4)) : Prop where
  localInverse : ∀ args ∈ profileDomain, ∃ (patch : Set (ℝ × ℝ)) (inverse : ℝ × ℝ → ℝ),
    IsOpen patch ∧ args ∈ patch ∧ ContDiffOn ℝ ∞ inverse patch ∧
    EqOn inverse (sourceSquare sectionMap) (patch ∩ profileDomain)
  range : ∀ args ∈ profileDomain, sourceSquare sectionMap args ∈ Ioc 0 1
  solves : ∀ args ∈ profileDomain,
    (sectionMap (Real.arcsin (√(sourceSquare sectionMap args))) (Real.arcsin args.2 / 3) 2) ^ 2 =
      args.1 / (1 + args.1)
  axialFace : ∀ cubic ∈ Icc (-1 : ℝ) 1, sourceSquare sectionMap (0, cubic) = 1
  sample : ∀ logq label : ℝ, label ∈ labels →
    let slopeSq := Real.exp (2 * logq)
    let center := physicalCenter param sectionMap logq label
    sectionBeta sectionMap logq label =
      Real.arcsin (√(sourceSquare sectionMap (slopeSq, Real.sin (3 * label)))) ∧
    center 2 = Real.exp logq / √(param + slopeSq) ∧ √(1 - center 2 ^ 2) = radius param slopeSq

def shell {dim : ℕ} (point : Vec (dim + 6)) := ‖((coordinates dim point).snd.fst : traceFree)‖

def slopeSquare {dim : ℕ} (point : Vec (dim + 6)) := ‖(coordinates dim point).fst‖ ^ 2

def angleHeight {dim : ℕ} (point : Vec (dim + 6)) := (coordinates dim point).snd.snd

def sourceDomain (dim : ℕ) : Set (Vec (dim + 6)) :=
  {point | 0 < shell point ∧ |angleHeight point| < tubeWidth}

def probe {dim : ℕ} (axis : Vec dim) (size slope label height : ℝ) :=
  meridianPoint axis !₂[size * Real.cos label, size * Real.sin label, slope, height]

def parallelMeridian (param : ℝ) (sectionMap : Field (Vec 4)) (slope label height : ℝ) : Vec 4 :=
  let square := slope ^ 2 / (1 + slope ^ 2)
  let angular := parallelSlice (sliceAtSquare sectionMap) square label height
  let radial := radius param (slope ^ 2)
  !₂[radial * angular 0, radial * angular 1, slope / √(param + slope ^ 2), radial * angular 2]

structure EquivariantMap (dim : ℕ) (forward : Vec (dim + 6) → Vec (dim + 6)) : Prop where
  smooth : ContDiffOn ℝ ∞ forward (sourceDomain dim)
  rotations : ∀ rotation orthogonal, ∀ point ∈ sourceDomain dim,
    forward (act rotation orthogonal point) = act rotation orthogonal (forward point)
  reflect : ∀ point ∈ sourceDomain dim, forward (reflection dim point) = reflection dim (forward point)

def MeridianLaw {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4))
    (forward : Vec (dim + 6) → Vec (dim + 6)) : Prop :=
  ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ size slope label height : ℝ,
    0 < size → 0 ≤ slope → label ∈ labels → |height| < tubeWidth →
    forward (probe axis size slope label height) =
      size • meridianPoint axis (parallelMeridian param sectionMap slope label height)

def HasTubeInverse {dim : ℕ} (forward : Vec (dim + 6) → Vec (dim + 6)) : Prop :=
  ∃ chart : OpenPartialHomeomorph (Vec (dim + 6)) (Vec (dim + 6)),
    chart.source = sourceDomain dim ∧ EqOn chart forward (sourceDomain dim) ∧
    ContDiffOn ℝ ∞ (fun point => chart.symm point) chart.target

structure ScalarLaw (dim : ℕ) (parity : ℝ) (field : Vec (dim + 6) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ field (sourceDomain dim)
  rotations : ∀ rotation orthogonal, ∀ point ∈ sourceDomain dim,
    field (act rotation orthogonal point) = field point
  reflect : ∀ point ∈ sourceDomain dim, field (reflection dim point) = parity * field point

def RegularValues {dim : ℕ} (field : Vec (dim + 6) → ℝ) (values : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ size logq label height : ℝ, 0 < size →
    label ∈ regularLabels → |height| < tubeWidth →
    field (probe axis size (Real.exp logq) label height) = values logq label height

def frozenTrace (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (logq label : ℝ) :=
  (physicalGeometry dim (dilatedSection param sectionMap) (sectionBeta sectionMap logq label) label).trace

def frozenRatio (param : ℝ) (sectionMap : Field (Vec 4)) (logq label height : ℝ) :=
  let slice := measureSlice (sectionSlice sectionMap) param logq label
  ∏ index : Fin 4, (Real.cos height - slice.curv index * Real.sin height)

def TraceLaw (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (trace : Vec (dim + 6) → ℝ) : Prop :=
  ScalarLaw dim (-1) trace ∧ RegularValues trace (fun logq label _ => frozenTrace dim param sectionMap logq label)

def JacobianLaw (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (jac : Vec (dim + 6) → ℝ) : Prop :=
  ScalarLaw dim 1 jac ∧ (∀ point ∈ sourceDomain dim, 0 < jac point) ∧ RegularValues jac (frozenRatio param sectionMap)

def coreWeight (param scale slopeSq : ℝ) := Real.smoothTransition (2 - radius param slopeSq / scale)

def Interpolates {dim : ℕ} (param scale : ℝ) (forward : Vec (dim + 6) → Vec (dim + 6))
    (trace jac core force : Vec (dim + 6) → ℝ) : Prop :=
  ∀ point ∈ sourceDomain dim, shell point = 1 → |angleHeight point| < innerWidth →
    let weight := coreWeight param scale (slopeSquare point)
    force (forward point) = weight * core (forward point) + (1 - weight) * (trace point / jac point)

def LocalizedCorrection {dim : ℕ} (forward : Vec (dim + 6) → Vec (dim + 6))
    (core force : Vec (dim + 6) → ℝ) : Prop :=
  HasCompactSupport (force - core) ∧ tsupport (force - core) ⊆ forward '' sourceDomain dim

private theorem exp_square (logq : ℝ) : (Real.exp logq) ^ 2 = Real.exp (2 * logq) := by
  rw [two_mul, Real.exp_add, pow_two]

private theorem unit_probe {dim : ℕ} {axis : Vec dim} (unitAxis : ‖axis‖ = 1) (logq label height : ℝ) :
    let point := probe axis 1 (Real.exp logq) label height
    shell point = 1 ∧ slopeSquare point = Real.exp (2 * logq) ∧ angleHeight point = height := by
  dsimp only
  constructor
  · simp [shell, probe, meridianPoint, EuclideanSpace.norm_eq, Fin.sum_univ_succ, Real.cos_sq_add_sin_sq]
  · simp [slopeSquare, angleHeight, probe, meridianPoint, norm_smul, unitAxis, exp_square]

def frozenSample {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4)) (axis : Vec dim)
    (logq label height : ℝ) :=
  let center := physicalCenter param sectionMap logq label
  let radial := √(1 - center 2 ^ 2)
  let point := parallelSlice (sectionSlice sectionMap) logq label height
  meridianPoint axis !₂[radial * point 0, radial * point 1, center 2, radial * point 2]

private theorem parallel_congr {first second : Field (Vec 3)} {left right : ℝ}
    (curves : first left = second right) (label height : ℝ) :
    parallelSlice first left label height = parallelSlice second right label height := by
  simp [parallelSlice, sliceNormal, derivAxis, curves]

private theorem parallel_at_log (sectionMap : Field (Vec 4)) (logq label height : ℝ) :
    parallelSlice (sliceAtSquare sectionMap) (Real.exp (2 * logq) / (1 + Real.exp (2 * logq))) label height =
      parallelSlice (sectionSlice sectionMap) logq label height := by
  apply parallel_congr _ label height
  rfl

private theorem forward_at_probe {dim : ℕ} {param : ℝ} {sectionMap : Field (Vec 4)}
    {forward : Vec (dim + 6) → Vec (dim + 6)} (radial : RadialLaw param sectionMap)
    (meridian : MeridianLaw param sectionMap forward) {axis : Vec dim} (unitAxis : ‖axis‖ = 1)
    {logq label height : ℝ} (inside : label ∈ labels) (small : |height| < tubeWidth) :
    forward (probe axis 1 (Real.exp logq) label height) = frozenSample param sectionMap axis logq label height := by
  rw [meridian axis unitAxis 1 (Real.exp logq) label height one_pos (Real.exp_pos _).le inside small, one_smul]
  obtain ⟨_, axialEq, radiusEq⟩ := radial.sample logq label inside
  simp only [frozenSample, parallelMeridian, exp_square, radiusEq, parallel_at_log]
  rw [axialEq]

theorem germs_of_interpolation {dim : ℕ} {param scale : ℝ} {sectionMap : Field (Vec 4)}
    {forward : Vec (dim + 6) → Vec (dim + 6)} {trace jac core force : Vec (dim + 6) → ℝ}
    (radial : RadialLaw param sectionMap) (meridian : MeridianLaw param sectionMap forward)
    (traces : TraceLaw dim param sectionMap trace) (jacobians : JacobianLaw dim param sectionMap jac)
    (formula : Interpolates param scale forward trace jac core force) :
    EqualTubeGerms (volumeError param sectionMap force) (bindingError param scale sectionMap core) := by
  intro axis unitAxis logq label height inside tested
  let base : Coords 6 := ![logq, label, height, 0, 0, 0]
  have nearLabel : ∀ᶠ coord : Coords 6 in 𝓝 base, coord 1 ∈ regularLabels :=
    (continuous_apply 1).continuousAt.eventually (isOpen_Ioo.mem_nhds inside)
  have nearHeight : ∀ᶠ coord : Coords 6 in 𝓝 base, |coord 2| < innerWidth :=
    (continuous_apply 2).abs.continuousAt.eventually_lt continuousAt_const
      (show |height| < innerWidth from lt_of_le_of_lt tested (by norm_num [innerWidth]))
  filter_upwards [nearLabel, nearHeight] with coord regular inner
  let point := probe axis 1 (Real.exp (coord 0)) (coord 1) (coord 2)
  obtain ⟨unitShell, slopeEq, heightEq⟩ := unit_probe unitAxis (coord 0) (coord 1) (coord 2)
  have wide : |coord 2| < tubeWidth := inner.trans (by norm_num [innerWidth, tubeWidth])
  have member : point ∈ sourceDomain dim := ⟨unitShell ▸ one_pos, heightEq ▸ wide⟩
  have same := forward_at_probe radial meridian unitAxis (logq := coord 0)
    (show coord 1 ∈ labels from ⟨by linarith [regular.1, Real.pi_pos], regular.2.le⟩) wide
  have value := formula point member unitShell (heightEq ▸ inner)
  have traceEq := traces.2 axis unitAxis 1 (coord 0) (coord 1) (coord 2) one_pos regular wide
  have jacEq := jacobians.2.2 axis unitAxis 1 (coord 0) (coord 1) (coord 2) one_pos regular wide
  have nz : jac point ≠ 0 := (jacobians.2.1 point member).ne'
  let sample := frozenSample param sectionMap axis (coord 0) (coord 1) (coord 2)
  let weight := coreWeight param scale (Real.exp (2 * coord 0))
  let physicalRadius := √(1 - (physicalCenter param sectionMap (coord 0) (coord 1) 2) ^ 2)
  change physicalRadius * (frozenRatio param sectionMap (coord 0) (coord 1) (coord 2) * force sample -
    frozenTrace dim param sectionMap (coord 0) (coord 1)) = weight * (physicalRadius *
      (frozenRatio param sectionMap (coord 0) (coord 1) (coord 2) * core sample - frozenTrace dim param sectionMap (coord 0) (coord 1)))
  change forward point = sample at same
  change slopeSquare point = _ at slopeEq
  change force (forward point) = coreWeight param scale (slopeSquare point) * core (forward point) + _ at value
  rw [slopeEq, same] at value
  change force sample = weight * core sample + (1 - weight) * (trace point / jac point) at value
  change trace point = frozenTrace dim param sectionMap (coord 0) (coord 1) at traceEq
  change jac point = _ at jacEq
  rw [← traceEq, ← jacEq, value]
  field_simp [nz]
  ring

end Cartan.FoldedSpliceOrbit
