import Cartan.Lib.FoldedSharpLevelCoordinates

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedSharpDistanceCharts

def heightHessian (metric : Coords 6 → SqMat 6) (coord : Coords 6) : SqMat 6 :=
  Matrix.of fun first second => -christoffel metric coord 2 first second

def heightThird (metric : Coords 6 → SqMat 6) (coord : Coords 6) (axis first second : Fin 6) : ℝ :=
  coordinateDeriv (heightHessian metric) coord axis first second -
    ∑ index : Fin 6, (christoffel metric coord index axis first * heightHessian metric coord index second +
      christoffel metric coord index axis second * heightHessian metric coord first index)

def heightThirdSq (metric : Coords 6 → SqMat 6) (coord : Coords 6) : ℝ :=
  let inverse := (metric coord)⁻¹
  let third := heightThird metric coord
  ∑ axis, ∑ first, ∑ second, ∑ axis', ∑ first', ∑ second',
    inverse axis axis' * inverse first first' * inverse second second' *
      third axis first second * third axis' first' second'

structure BoundsAt (metric : Coords 6 → SqMat 6) (coord : Coords 6)
    (speed curvature thirdSize : ℝ) : Prop where
  speed_sq : (metric coord)⁻¹ 2 2 ≤ speed ^ 2
  hessian : ∀ weights, |quadratic (heightHessian metric coord) weights| ≤
    curvature * quadratic (metric coord) weights
  third_sq : heightThirdSq metric coord ≤ thirdSize ^ 2

def regularRays (param : ℝ) (sectionMap : Field (Vec 4)) : Set (AngularCylinder.Point 6) :=
  {point | ∃ (logq label amplitude : ℝ) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
    |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) ∧ |amplitude| < 1 / 2 ^ 22 ∧
    |point.1| = AngularCylinder.stripTime param (Real.exp logq) ∧
    point.2 = FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude}

end Cartan.FoldedSharpDistanceCharts
