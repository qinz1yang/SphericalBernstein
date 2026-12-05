import Cartan.Lib.FoldedChamberHessianFiber
import Cartan.Lib.FoldedCoreSlabModel

noncomputable section

namespace Cartan.FoldedSlabDistanceFrame

open FoldedChamberHessianFiber

def timeEntry (points : Field (Vec 3)) (param logq label : ℝ) : ℝ :=
  let speed := fun time angle => (measureSlice points param time angle).speed
  (measureSlice points param logq label).drift * derivAxis 1 speed logq label -
    timeRate param logq * derivAxis 0 speed logq label

def centerBlockBound (acceleration gradient curvature bound : ℝ) : Prop :=
  ∀ time meridian : ℝ,
    |acceleration * time ^ 2 - 2 * gradient * time * meridian - curvature * meridian ^ 2| ≤
      bound * (time ^ 2 + meridian ^ 2)

def parallelFormBound (fiber : Fiber) (acceleration offset bound : ℝ) : Prop :=
  let stretch := fun index => Real.cos offset - fiber.curv index * Real.sin offset
  let bent := fun index => (Real.sin offset + fiber.curv index * Real.cos offset) / stretch index
  ∀ (time : ℝ) (angular : Coords 4),
    |(acceleration - Real.sin offset / stretch 0 * fiber.gradient ^ 2) * time ^ 2 -
      2 * (fiber.gradient / stretch 0) * time * angular 0 -
      ∑ index, bent index * angular index ^ 2| ≤ bound * (time ^ 2 + ∑ index, angular index ^ 2)

def ReadsPositive (param : ℝ) (sectionMap : Field (Vec 4)) (distance : AngularCylinder.Point 6 → ℝ) : Prop :=
  ∀ logq, Real.exp logq ∈ Set.Ioo (1 / 4 : ℝ) 13 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6),
    ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 → ∀ rotation,
      let point := FoldedCoreSlab.ray param sectionMap logq label offset rotation
      ContDiffAt ℝ 2 distance point ∧ distance point = offset

end Cartan.FoldedSlabDistanceFrame
