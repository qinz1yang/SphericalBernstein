import Mathlib

noncomputable section

open scoped Topology

namespace Cartan.EllipticContinuation

def energyRealization {strong target : Type*} (energy : Type*)
    [NormedAddCommGroup strong] [NormedSpace ℝ strong]
    [NormedAddCommGroup target] [NormedSpace ℝ target]
    [NormedAddCommGroup energy] [InnerProductSpace ℝ energy]
    (linearization : strong →L[ℝ] target) : Prop :=
  ∃ (inclusion : strong →L[ℝ] energy) (load : target →L[ℝ] energy) (shift : energy →L[ℝ] energy),
    Function.Injective inclusion ∧ Function.Injective load ∧ IsCompactOperator shift ∧
    (∀ left right, inner ℝ (shift left) right = inner ℝ left (shift right)) ∧
    (∀ field, field - shift field = 0 → field = 0) ∧
    (∀ strongField, inclusion strongField - shift (inclusion strongField) = load (linearization strongField)) ∧
    ∃ estimate : ℝ, 0 < estimate ∧ ∀ weakField rhs, weakField - shift weakField = load rhs →
      ∃ strongField, inclusion strongField = weakField ∧ ‖strongField‖ ≤ estimate * (‖rhs‖ + ‖weakField‖)

def regularChart {state : Type*} (strong target energy : Type*) [MetricSpace state]
    [NormedAddCommGroup strong] [NormedSpace ℝ strong] [NormedAddCommGroup target] [NormedSpace ℝ target]
    [NormedAddCommGroup energy] [InnerProductSpace ℝ energy]
    (solutions : Set (ℝ × state)) (point : ℝ × state) : Prop :=
  ∃ (chart : OpenPartialHomeomorph state strong) (equation : ℝ × strong → target),
    point.2 ∈ chart.source ∧ ContDiffAt ℝ 1 equation (point.1, chart point.2) ∧
    (∀ᶠ other in nhdsWithin point (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ),
      other ∈ solutions ↔ equation (other.1, chart other.2) = 0) ∧
    energyRealization energy (fderiv ℝ (fun field => equation (point.1, field)) (chart point.2))

def closedGate {state : Type*} (solutions : Set (ℝ × state)) (gauge : ℝ × state → ℝ) : Set (ℝ × state) :=
  {point | point.1 ∈ Set.Icc 0 1 ∧ point ∈ solutions ∧ gauge point ≤ 0}

end Cartan.EllipticContinuation
