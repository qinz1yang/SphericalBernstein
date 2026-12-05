import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

namespace Cartan.FoldedSlabRayCoordinates

open Set AngularCylinder
open scoped ContDiff

abbrev Base := ℝ × Vec 5
abbrev Source := Base × ℝ

def base : Set Base := {site | Real.exp site.1 ∈ Ioo (1 / 4) 13 ∧ site.2 ≠ 0}

def domain : Set Source := base ×ˢ Ioo (-(1 / 2 ^ 22)) (1 / 2 ^ 22)

def matrixDirection (label : ℝ) (rotation : FoldedBindingDisk.Rotation) : Vec 5 :=
  FoldedBindingDisk.rotatedMatrix rotation (Real.cos label) (Real.sin label)

def RayValues (param : ℝ) (sectionMap : Field (Vec 4)) (forward : Source → Point 6) : Prop :=
  ∀ logq, Real.exp logq ∈ Ioo (1 / 4) 13 → ∀ label ∈ SharpContinuation.labels,
    ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 → ∀ rotation,
      let point := FoldedCoreSlab.ray param sectionMap logq label offset rotation
      ‖point.2‖ = 1 ∧ ∀ scale : ℝ, 0 < scale →
        forward ((logq, scale • matrixDirection label rotation), offset) =
          (point.1, scale • point.2)

structure Chart (param : ℝ) (sectionMap : Field (Vec 4)) where
  forward : Source → Point 6
  read : Point 6 → Source
  ray_values : RayValues param sectionMap forward
  smooth_forward : ContDiffOn ℝ ∞ forward domain
  open_image : IsOpen (forward '' domain)
  left_inverse : LeftInvOn read forward domain
  smooth_read : ContDiffOn ℝ ∞ read (forward '' domain)

def Chart.distance {param sectionMap} (chart : Chart param sectionMap) (point : Point 6) : ℝ :=
  (chart.read point).2

def HeightLift (height : Field ℝ) (field : Base → ℝ) : Prop :=
  ContDiffOn ℝ ∞ field base ∧ ∀ logq, Real.exp logq ∈ Ioo (1 / 4) 13 →
    ∀ label ∈ SharpContinuation.labels, ∀ rotation,
      field (logq, matrixDirection label rotation) = height logq label

end Cartan.FoldedSlabRayCoordinates
