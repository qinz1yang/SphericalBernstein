import Cartan.Lib.FoldedSharpLevelCoordinates
import Cartan.Lib.FoldedBindingDisk
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedDoubledRayAtlas

open AngularCylinder FoldedSharpLevelCoordinates

abbrev RayMap := ℝ × Vec 5 × ℝ → Vec 6

def sourceDirection (rotation : FoldedBindingDisk.Rotation) (label : ℝ) : Vec 5 :=
  FoldedBindingDisk.rotatedMatrix rotation (Real.cos label) (Real.sin label)

def puncturedBase : Set (Point 5) := {point | point.2 ≠ 0}

structure Forward (param : ℝ) (sectionMap : Field (Vec 4)) (ray : RayMap) : Prop where
  smooth : ContDiffOn ℝ ∞ ray {site | site.2.1 ≠ 0}
  even : ∀ time input amplitude, ray (-time, input, amplitude) = ray (time, input, amplitude)
  regular : ∀ logq label, label ∈ SharpContinuation.labels → ∀ rotation time,
    |time| = stripTime param (Real.exp logq) → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 →
      ray (time, sourceDirection rotation label, amplitude) = orbitRay sectionMap rotation logq label amplitude

structure Coordinates (ray : RayMap) where
  tube : Set (Point 6)
  tube_open : IsOpen tube
  distance : Point 6 → ℝ
  foot : Point 6 → Point 5
  smooth_distance : ContDiffOn ℝ ∞ distance tube
  smooth_foot : ContDiffOn ℝ ∞ foot tube
  foot_mem : MapsTo foot tube puncturedBase
  angular_unit : ∀ point ∈ tube, ‖point.2‖ = 1 → ‖(grad distance point).2‖ = 1
  normalize : ∀ point ∈ tube, point.2 ≠ 0 ∧ (point.1, direction point.2) ∈ tube
  reflect : ∀ point ∈ tube, reflectTime point ∈ tube ∧ distance (reflectTime point) = distance point ∧
    foot (reflectTime point) = reflectTime (foot point)
  reads : ∀ time label, label ∈ SharpContinuation.labels → ∀ rotation amplitude, |amplitude| < 1 / 2 ^ 22 →
    let input := sourceDirection rotation label
    let point : Point 6 := (time, ray (time, input, amplitude))
    point ∈ tube ∧ ‖point.2‖ = 1 ∧ distance point = amplitude ∧ foot point = (time, input)
  covers : ∀ point ∈ tube, ‖point.2‖ = 1 → ∃ label ∈ SharpContinuation.labels, ∃ rotation amplitude,
    |amplitude| < 1 / 2 ^ 22 ∧ point.2 = ray (point.1, sourceDirection rotation label, amplitude)

structure HeightValues (param : ℝ) (height : Field ℝ) (lift : Point 5 → ℝ) : Prop where
  even : ∀ point, lift (reflectTime point) = lift point
  regular : ∀ logq label, label ∈ SharpContinuation.labels → ∀ rotation time,
    |time| = stripTime param (Real.exp logq) → ∀ scale : ℝ, 0 < scale →
      lift (time, scale • sourceDirection rotation label) = height logq label

def samples (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) : Set (Point 6) :=
  {point | ∃ logq label rotation, label ∈ SharpContinuation.labels ∧
    |point.1| = stripTime param (Real.exp logq) ∧
    point.2 = orbitRay sectionMap rotation logq label (height logq label)}

end Cartan.FoldedDoubledRayAtlas
