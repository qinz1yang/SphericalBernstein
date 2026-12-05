import Mathlib

noncomputable section

open scoped ContDiff

namespace Cartan.DivergenceJets

abbrev Space (dim : ℕ) := EuclideanSpace ℝ (Fin dim)
abbrev Jet (dim : ℕ) := Space dim × ℝ × Space dim
abbrev smoothOrder := (∞ : ℕ∞ω)

def firstJet {dim : ℕ} (graph : Space dim → ℝ) (point : Space dim) : Jet dim :=
  (point, graph point, gradient graph point)

def jetTube {dim : ℕ} (domain : Set (Space dim)) (graph : Space dim → ℝ)
    (buffer : ℝ) : Set (Jet dim) :=
  {jet | jet.1 ∈ domain ∧ ∃ point ∈ domain, dist jet (firstJet graph point) < buffer}

def divergence {dim : ℕ} (flux : Jet dim → Space dim) (graph : Space dim → ℝ)
    (point : Space dim) : ℝ :=
  ∑ index : Fin dim, fderiv ℝ (fun pos => flux (firstJet graph pos) index) point
    (EuclideanSpace.single index 1)

def slopeDerivative {dim : ℕ} (flux : Jet dim → Space dim) (jet : Jet dim) :=
  fderiv ℝ (fun slope => flux (jet.1, jet.2.1, slope)) jet.2.2

structure ControlledEquation {dim : ℕ} (domain : Set (Space dim))
    (firstBound buffer lower upper : ℝ) (bounds : ℕ → ℝ) (flux : Jet dim → Space dim)
    (source : Jet dim → ℝ) (graph : Space dim → ℝ) : Prop where
  regular : ContDiffOn ℝ 3 graph domain
  height : ∀ point ∈ domain, |graph point| ≤ firstBound
  slope : ∀ point ∈ domain, ‖gradient graph point‖ ≤ firstBound
  equation : ∀ point ∈ domain, divergence flux graph point = source (firstJet graph point)
  coefficients : ∀ jet ∈ jetTube domain graph buffer,
    ContDiffAt ℝ ∞ flux jet ∧ ContDiffAt ℝ ∞ source jet
  derivatives : ∀ order jet, jet ∈ jetTube domain graph buffer →
    ‖iteratedFDeriv ℝ order flux jet‖ ≤ bounds order ∧
    ‖iteratedFDeriv ℝ order source jet‖ ≤ bounds order
  symmetric : ∀ jet ∈ jetTube domain graph buffer, ∀ left right,
    inner ℝ (slopeDerivative flux jet left) right = inner ℝ left (slopeDerivative flux jet right)
  elliptic : ∀ jet ∈ jetTube domain graph buffer, ∀ vec,
    lower * ‖vec‖ ^ 2 ≤ inner ℝ (slopeDerivative flux jet vec) vec ∧
    inner ℝ (slopeDerivative flux jet vec) vec ≤ upper * ‖vec‖ ^ 2

end Cartan.DivergenceJets
