import Cartan.Lib.MovingAngularTubeJets

noncomputable section

namespace Cartan.AngularCylinder.AngularTube

variable {dim : ℕ} (tube : AngularTube dim)

def sliceFrame (base : Point dim) (index : Fin dim) : Vector (dim + 2) :=
  angularDiff tube.center base (EuclideanSpace.single index 1)

def rayNormal (base : Point dim) (height : ℝ) : Vector (dim + 2) :=
  (-Real.sin height) • tube.center base + Real.cos height • tube.normal base

def rayMeridian (base : Point dim) (height : ℝ) : Point (dim + 2) :=
  (1, tube.normalSpeed base • tube.rayNormal base height)

def rayLabelShift (base : Point dim) (curvatures : Fin dim → ℝ) (height : ℝ) : Vector dim :=
  ∑ index : Fin dim,
    (inner ℝ (fderiv ℝ tube.center base (1, 0)) (tube.sliceFrame base index) -
      Real.tan height / (1 - curvatures index * Real.tan height) *
        angularDiff tube.normalSpeed base (EuclideanSpace.single index 1)) •
      EuclideanSpace.single index 1

def sliceHessianDiagonal (base : Point dim) (height : ℝ) (index : Fin dim) : ℝ :=
  let direction : Point (dim + 2) := (0, tube.sliceFrame base index)
  hessian tube.distance (tube.ray base height) direction direction

def meridianHessianDiagonal (base : Point dim) (height : ℝ) : ℝ :=
  let direction := tube.rayMeridian base height
  hessian tube.distance (tube.ray base height) direction direction / (1 + tube.normalSpeed base ^ 2)

end Cartan.AngularCylinder.AngularTube
