import Cartan.Lib.WeakTraceBallApproximation

open MeasureTheory

namespace Cartan.OrderedWeakDerivatives

variable {dim : ℕ}

def LocalL2 (domain : Set (Vec dim)) (field : Vec dim → ℝ) : Prop :=
  ∀ compactSet : Set (Vec dim), IsCompact compactSet → compactSet ⊆ domain →
    MemLp field 2 (volume.restrict compactSet)

def HasL2Derivative (domain : Set (Vec dim)) (value : Vec dim → ℝ) :
    List (Fin dim) → (Vec dim → ℝ) → Prop
  | [], field => LocalL2 domain field ∧ value =ᵐ[volume.restrict domain] field
  | direction :: tail, field => LocalL2 domain field ∧ ∃ previous,
      HasL2Derivative domain value tail previous ∧
      DeGiorgi.HasWeakPartialDeriv direction field previous domain

structure PrincipalEquation (domain : Set (Vec dim)) (principal : Vec dim → Vec dim →L[ℝ] Vec dim)
    (value : Vec dim → ℝ) (derivative : Vec dim → Vec dim) (source : Vec dim → ℝ) : Prop where
  valueL2 : LocalL2 domain value
  componentL2 : ∀ direction, LocalL2 domain (fun point => derivative point direction)
  sourceL2 : LocalL2 domain source
  weakGradient : DeGiorgi.HasWeakGrad derivative value domain
  weakDivergence : DeGiorgi.HasWeakDiv source (fun point => principal point (derivative point)) domain

def QuotientsBounded (domain : Set (Vec dim)) (field : Vec dim → ℝ) : Prop :=
  ∀ (center : Vec dim) (radius : ℝ), 0 < radius → Metric.closedBall center radius ⊆ domain →
    ∃ step bound : ℝ, 0 < step ∧ 0 ≤ bound ∧ ∀ (direction : Fin dim) (shift : ℝ),
      0 < |shift| → |shift| < step →
      eLpNorm (fun point =>
        (field (point + shift • EuclideanSpace.single direction (1 : ℝ)) - field point) / shift)
        2 (volume.restrict (Metric.ball center radius)) ≤ ENNReal.ofReal bound

end Cartan.OrderedWeakDerivatives
