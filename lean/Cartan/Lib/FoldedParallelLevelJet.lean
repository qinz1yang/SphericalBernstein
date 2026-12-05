import Cartan.Lib.FoldedChamberHessianFiber
import Cartan.Lib.FoldedContactGram
import Cartan.Lib.FoldedSharpParallelRayLaws

noncomputable section

namespace Cartan.FoldedParallelLevelJet

open AngularCylinder FoldedChamberHessianFiber FoldedSharpLevelCoordinates

def SignedFrames (param : ℝ) (points : Field (Vec 3)) : Prop :=
  ∀ logq label : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) →
    FoldedContactGram.Frame points param logq label ∧
    (∀ index : Fin 3, sliceGap (points logq label) index ≠ 0) ∧
    ∀ index : Fin 4, |(measureSlice points param logq label).curv index| ≤ 6

def RayGradient (param : ℝ) (sectionMap : Field (Vec 4)) (distance : Point 6 → ℝ) : Prop :=
  ∀ logq label : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ angle : ℝ,
    |angle| < 1 / 2 ^ 22 → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ),
      |time| = stripTime param (Real.exp logq) →
      let ray := orbitRay sectionMap rotation logq label
      let speed := (measureSlice (Folded.sectionSlice sectionMap) param logq label).speed
      grad distance (time, ray angle) = (if 0 < time then -speed else speed, deriv ray angle)

def projectedAxis (distance : Point 6 → ℝ) (point : Point 6) (index : Fin 6) : Vec 6 :=
  let axis := EuclideanSpace.single index (1 : ℝ)
  let normal := (grad distance point).2
  axis - inner ℝ point.2 axis • point.2 - inner ℝ normal axis • normal

def planeMatrix (distance : Point 6 → ℝ) (point : Point 6) : SqMat 6 :=
  let tangentAxis := projectedAxis distance point
  Matrix.of fun row col => inner ℝ (tangentAxis row) (tangentAxis col)

def shapeMatrix (distance : Point 6 → ℝ) (point : Point 6) : SqMat 6 :=
  let tangentAxis := projectedAxis distance point
  Matrix.of fun row col => -hessian distance point (0, tangentAxis col) (0, tangentAxis row)

def speedMatrix (distance : Point 6 → ℝ) (point : Point 6) : SqMat 6 :=
  let mixed := fun index => hessian distance point (0, projectedAxis distance point index) (1, 0)
  Matrix.of fun row col => mixed row * mixed col / (1 + (grad distance point).1 ^ 2)

def lineMatrix (axis : Vec 6) : SqMat 6 := Matrix.of fun row col => axis row * axis col

def PrincipalJet (distance : Point 6 → ℝ) (point : Point 6) (angle : ℝ) (fiber : Fiber) : Prop :=
  let stretch := fun index => FoldedContactFiber.stretch (fiber.curv index) angle
  let bent := fun index => (Real.sin angle + fiber.curv index * Real.cos angle) / stretch index
  ∃ axes : Fin 4 → Vec 6, Orthonormal ℝ axes ∧
    planeMatrix distance point = ∑ index, lineMatrix (axes index) ∧
    shapeMatrix distance point = ∑ index, bent index • lineMatrix (axes index) ∧
    speedMatrix distance point =
      ((fiber.gradient / stretch 0) ^ 2 / (1 + fiber.speed ^ 2)) • lineMatrix (axes 0)

def guardedDet (value : ℝ) : ℝ :=
  1 + Real.smoothTransition (32 * value - 1) * (value - 1)

def coefficient (distance : Point 6 → ℝ) (point : Point 6) : ℝ :=
  let angle := distance point
  let plane := planeMatrix distance point
  let shape := shapeMatrix distance point
  let scale : SqMat 6 := 1 + (Real.cos angle - 1) • plane + Real.sin angle • shape
  let numerator := plane + shape * shape + speedMatrix distance point
  Real.sinc angle * (numerator * scale.adjugate).trace / guardedDet scale.det

end Cartan.FoldedParallelLevelJet
