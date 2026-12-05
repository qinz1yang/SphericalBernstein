import Cartan.Lib.WeakTraceBallApproximation
import Cartan.Lib.ScalarElliptic.Moser.WeakFormulation.SmoothTests

noncomputable section

open MeasureTheory

namespace Cartan.WeakTraceBallDirichlet

def pairNorm {dim : ℕ} (domain : Set (Vec dim)) (value : Vec dim → ℝ)
    (derivative : Vec dim → Vec dim) : ℝ :=
  lpNorm value 2 (volume.restrict domain) + lpNorm derivative 2 (volume.restrict domain)

def residual {dim : ℕ} (domain : Set (Vec dim))
    (principal : Vec dim → Vec dim →L[ℝ] Vec dim) (potential load value : Vec dim → ℝ)
    (derivative : Vec dim → Vec dim) (probe : Vec dim → ℝ) : ℝ :=
  (∫ point in domain, load point * probe point) -
    ∫ point in domain, inner ℝ (principal point (derivative point)) (gradient probe point) +
      potential point * value point * probe point

def CoerciveOnTests {dim : ℕ} (domain : Set (Vec dim))
    (data : WeakTraceBallApproximation.SmoothData dim) (constant : ℝ) : Prop :=
  ∀ probe : Vec dim → ℝ, DeGiorgi.IsSmoothTestOn domain probe →
    constant * (pairNorm domain probe (gradient probe)) ^ 2 ≤
      ∫ point in domain, inner ℝ (data.principal point (gradient probe point)) (gradient probe point) +
        data.potential point * probe point * probe point

end Cartan.WeakTraceBallDirichlet
