import Cartan.Lib.AngularProductCylinder

noncomputable section

open scoped ContDiff

namespace Cartan.AngularCylinder

def angularDiff {dim : ℕ} {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    (field : Point dim → target) (base : Point dim) (vec : Vector dim) : target :=
  fderiv ℝ field base (0, vec)

def parallelPoint {dim : ℕ} (center normal : Point dim → Vector (dim + 2))
    (base : Point dim) (height : ℝ) : Point (dim + 2) :=
  (base.1, Real.cos height • center base + Real.sin height • normal base)

structure AngularTube (dim : ℕ) where
  patch : Set (Point dim)
  patch_open : IsOpen patch
  center : Point dim → Vector (dim + 2)
  normal : Point dim → Vector (dim + 2)
  radius : ℝ
  radius_pos : 0 < radius
  distance : Point (dim + 2) → ℝ
  smooth_center : ContDiffOn ℝ ∞ center patch
  smooth_normal : ContDiffOn ℝ ∞ normal patch
  frame : ∀ base ∈ patch, ‖center base‖ = 1 ∧ ‖normal base‖ = 1 ∧
    inner ℝ (center base) (normal base) = 0
  immersion : ∀ base ∈ patch, Function.Injective (angularDiff center base)
  perpendicular : ∀ base ∈ patch, ∀ vec, inner ℝ (angularDiff center base vec) (normal base) = 0
  smooth_distance : ∀ base ∈ patch, ∀ height : ℝ, |height| < radius →
    ContDiffAt ℝ ∞ distance (parallelPoint center normal base height)
  inverse_height : ∀ base ∈ patch, ∀ height : ℝ, |height| < radius →
    distance (parallelPoint center normal base height) = height

def AngularTube.ray {dim : ℕ} (tube : AngularTube dim) := parallelPoint tube.center tube.normal

def AngularTube.normalSpeed {dim : ℕ} (tube : AngularTube dim) (base : Point dim) : ℝ :=
  inner ℝ (fderiv ℝ tube.center base (1, 0)) (tube.normal base)

def AngularTube.principalCoordinates {dim : ℕ} (tube : AngularTube dim) (base : Point dim)
    (curvatures : Fin dim → ℝ) : Prop :=
  let frame := fun index : Fin dim => angularDiff tube.center base (EuclideanSpace.single index 1)
  Orthonormal ℝ frame ∧ ∀ index, angularDiff tube.normal base (EuclideanSpace.single index 1) =
    (-curvatures index) • frame index

def tanRatio (height : ℝ) : ℝ := if height = 0 then 1 else Real.tan height / height

def AngularTube.traceCoefficient {dim : ℕ} (tube : AngularTube dim) (base : Point dim)
    (curvatures : Fin dim → ℝ) (height : ℝ) : ℝ :=
  tanRatio height * ∑ index : Fin dim,
    (1 + curvatures index ^ 2 +
      angularDiff tube.normalSpeed base (EuclideanSpace.single index 1) ^ 2 /
        (1 + tube.normalSpeed base ^ 2)) / (1 - curvatures index * Real.tan height)

def AngularTube.traceAt {dim : ℕ} (tube : AngularTube dim) (drift : ℝ → ℝ)
    (base : Point dim) (height : ℝ) : ℝ := parallelTrace drift tube.distance (tube.ray base height)

def AngularTube.metricBound {dim : ℕ} (tube : AngularTube dim) (height : Point dim → ℝ)
    (base : Point dim) (bound : ℝ) : Prop :=
  ∀ vec : Point dim, |fderiv ℝ height base vec| ≤ bound *
    length (fderiv ℝ (fun label => tube.ray label (height label)) base vec)

end Cartan.AngularCylinder
