import Mathlib
import Cartan.Lib.PhysicalDivergenceJets

/-!
# Interfaces for interior elliptic regularity on Euclidean balls

Standard notions used to cut Lemma 10 (interior estimates for the physical divergence equation)
into a linear De Giorgi step, a linear Schauder step and the calculus that connects them to the
quasilinear equation `Cartan.DivergenceJets.ControlledEquation`.

* `HolderJetBound domain order exponent bound u`: `u` is `C^order` on `domain`, all its
  derivatives of order at most `order` are bounded by `bound` there, and its derivative of order
  `order` is Hölder continuous with the given exponent and constant `bound` there
  (the usual `C^{k,β}` norm bound).
* `fieldDivergence field x`: the Euclidean divergence `∑ᵢ ∂ᵢ fieldᵢ` at `x`.
* `DivergenceFormSolution`: a classical solution of the linear divergence-form equation
  `div (coeff ∇sol) = div field` with a symmetric uniformly elliptic coefficient matrix,
  bounded solution and bounded field.
* `NondivergenceEquation`: a classical `C²` solution of the linear nondivergence equation
  `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ sol = rhs` with a symmetric uniformly elliptic coefficient matrix.
-/

noncomputable section

namespace Cartan.EllipticRegularity

open Cartan.DivergenceJets

/-- Interior `C^{k,β}` bounds on a set: `u` is `C^order` there, every derivative of order at
most `order` has norm at most `bound`, and the derivative of order `order` is Hölder continuous
with exponent `exponent` and constant `bound`. -/
structure HolderJetBound {dim : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (domain : Set (Space dim)) (order : ℕ) (exponent bound : ℝ) (u : Space dim → E) : Prop where
  regular : ContDiffOn ℝ order u domain
  bounded : ∀ j ≤ order, ∀ x ∈ domain, ‖iteratedFDeriv ℝ j u x‖ ≤ bound
  holder : ∀ x ∈ domain, ∀ y ∈ domain,
    ‖iteratedFDeriv ℝ order u x - iteratedFDeriv ℝ order u y‖ ≤ bound * ‖x - y‖ ^ exponent

/-- The Euclidean divergence `∑ᵢ ∂ᵢ fieldᵢ` of a vector field at a point. -/
def fieldDivergence {dim : ℕ} (field : Space dim → Space dim) (x : Space dim) : ℝ :=
  ∑ i : Fin dim, fderiv ℝ (fun y => field y i) x (EuclideanSpace.single i 1)

/-- A classical solution of `div (coeff ∇sol) = div field` on `domain`: `sol` is `C²`, the
coefficient and the field are `C¹`, the coefficient is symmetric with ellipticity constants
`lower`, `upper`, and both `|sol|` and `‖field‖` are at most `bound`. -/
structure DivergenceFormSolution {dim : ℕ} (domain : Set (Space dim)) (lower upper bound : ℝ)
    (coeff : Space dim → Space dim →L[ℝ] Space dim) (field : Space dim → Space dim)
    (sol : Space dim → ℝ) : Prop where
  regular : ContDiffOn ℝ 2 sol domain
  coeffRegular : ContDiffOn ℝ 1 coeff domain
  fieldRegular : ContDiffOn ℝ 1 field domain
  symmetric : ∀ x ∈ domain, ∀ left right,
    inner ℝ (coeff x left) right = inner ℝ left (coeff x right)
  elliptic : ∀ x ∈ domain, ∀ vec,
    lower * ‖vec‖ ^ 2 ≤ inner ℝ (coeff x vec) vec ∧ inner ℝ (coeff x vec) vec ≤ upper * ‖vec‖ ^ 2
  height : ∀ x ∈ domain, |sol x| ≤ bound
  fieldBound : ∀ x ∈ domain, ‖field x‖ ≤ bound
  equation : ∀ x ∈ domain,
    fieldDivergence (fun y => coeff y (gradient sol y)) x = fieldDivergence field x

/-- A classical `C²` solution of `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ sol = rhs` on `domain`, where
`aⁱʲ(x) = ⟪eᵢ, coeff x eⱼ⟫` is symmetric with ellipticity constants `lower`, `upper`. -/
structure NondivergenceEquation {dim : ℕ} (domain : Set (Space dim)) (lower upper : ℝ)
    (coeff : Space dim → Space dim →L[ℝ] Space dim) (rhs : Space dim → ℝ)
    (sol : Space dim → ℝ) : Prop where
  regular : ContDiffOn ℝ 2 sol domain
  symmetric : ∀ x ∈ domain, ∀ left right,
    inner ℝ (coeff x left) right = inner ℝ left (coeff x right)
  elliptic : ∀ x ∈ domain, ∀ vec,
    lower * ‖vec‖ ^ 2 ≤ inner ℝ (coeff x vec) vec ∧ inner ℝ (coeff x vec) vec ≤ upper * ‖vec‖ ^ 2
  equation : ∀ x ∈ domain,
    ∑ i : Fin dim, ∑ j : Fin dim,
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (coeff x (EuclideanSpace.single j 1)) *
        iteratedFDeriv ℝ 2 sol x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = rhs x

end Cartan.EllipticRegularity
