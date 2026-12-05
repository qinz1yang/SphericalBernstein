import Cartan.Defs

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.Folded

structure BufferedTube (data : MovingData) (param : ℝ) : Prop where
  radial : ∀ label ∈ Icc (0 : ℝ) (Real.pi / 6), ∀ radial ∈ Icc (0 : ℝ) 1,
    0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3 * label) ^ 2)).2.1 ∧
    0 < axialScale data param radial label ∧
    derivWithin (fun arg => targetSq data param arg label) (Icc 0 1) radial < 0
  regular : ∀ logq label height : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| ≤ 1 / 2 ^ 15 →
    let points := angularSlice data param
    let slice := measureSlice points param logq label
    sheetBounds points param logq label height ∧ 1 / 4096 ≤ slice.jac ∧ slice.length ≤ 8
  support : ∀ logq : ℝ, let points := angularSlice data param
    let labels := Icc (-(Real.pi / 6)) (Real.pi / 6)
    InjOn (points logq) labels ∧ ∀ label ∈ labels, ∀ other ∈ labels,
      let chord := points logq other - points logq label
      2 * |⟪sliceNormal points logq label, chord⟫_ℝ| ≤ 2560 * ‖chord‖ ^ 2

def forceJet (data : MovingData) (param : ℝ) (prescribed : Bool) (coord : Coords 6)
    (value radial angular : ℝ) : Coords 6 :=
  let beta := fun pos : Coords 6 => sourceBeta data param (pos 0) (pos 1)
  let multiplier := conversion data param prescribed
  fun axis => value * coordinateDeriv multiplier coord axis + multiplier coord *
    (radial * coordinateDeriv beta coord axis + if axis = 1 then angular * Real.sin (beta coord) else 0)

def contactDrop (data : MovingData) (param logq label amp : ℝ) (shape : Field ℝ) : Prop :=
  let trace := contactTrace (angularSlice data param) param
  amp * (trace (fun time angle => amp * shape time angle) logq label -
    trace (fun _ _ => 0) logq label) ≤ -(amp ^ 2)

structure CylinderBounds (data : MovingData) (param : ℝ) : Prop where
  metric : ∀ logq label height : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| ≤ 1 / 2 ^ 15 →
    tensorBounds (angularSlice data param) param ![logq, label, height, 0, 0, 0]
  slice : ∀ logq label : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    let measure := measureSlice (angularSlice data param) param
    let slice := measure logq label
    let speed := √(1 + slice.speed ^ 2)
    (∑ index, slice.curv index ^ 2) < 25 ∧ speed < 13 / 10 ∧
    |deriv (fun angle => (measure logq angle).speed) label / slice.length| < 2 ∧
    slice.length ^ 2 ≤ 10 * slice.jac * speed
  conversion : ∀ logq label height : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| ≤ 1 / 2 ^ 15 →
    let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
    ∀ (prescribed : Bool) (value radial angular : ℝ),
      |Cartan.conversion data param prescribed coord * value| ≤ 2 * |value| ∧
      quadratic (tubeMetric (angularSlice data param) param coord)⁻¹
        (forceJet data param prescribed coord value radial angular) ≤
        (16 * |value| + 8 * √(radial ^ 2 + angular ^ 2)) ^ 2
  ends : ∀ logq label amp : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |amp| ≤ 1 / 2 ^ 20 →
    (Real.exp logq ≤ 3 / 8 → contactDrop data param logq label amp (fun time _ => 1 - 4 * Real.exp (2 * time))) ∧
    (11 ≤ Real.exp logq → contactDrop data param logq label amp
      (fun _ angle => 1 + 5 * Real.sin (3 * angle) - Real.sin (3 * angle) ^ 2))

end Cartan.Folded
