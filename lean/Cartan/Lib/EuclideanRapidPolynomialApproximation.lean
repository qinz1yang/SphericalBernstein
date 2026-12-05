import Cartan.Lib.RoundPatchCalculus

noncomputable section

namespace Cartan.PolyApprox

def eval {dim : ℕ} (poly : MvPolynomial (Fin dim) ℝ) (point : Cartan.Round.Space dim) : ℝ :=
  MvPolynomial.eval (fun index => point index) poly

def RapidOnBall {dim : ℕ} (radius : ℝ) (field : Cartan.Round.Space dim → ℝ)
    (polys : ℕ → MvPolynomial (Fin dim) ℝ) : Prop :=
  (∀ index, (polys index).totalDegree ≤ index) ∧
    ∀ order : ℕ, ∃ bound : ℝ, 0 ≤ bound ∧ ∀ index (point : Cartan.Round.Space dim),
      ‖point‖ ≤ radius → |eval (polys index) point - field point| ≤ bound / ((index : ℝ) + 1) ^ order

end Cartan.PolyApprox
