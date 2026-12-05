import Cartan.Lib.PhysicalEulerAtlas

namespace Cartan.EulerHolderTaylor

abbrev Bound {dim : ℕ} (domain : Set (Vec dim)) (bound : ℝ) (field : Vec dim → ℝ) :=
  EllipticRegularity.HolderJetBound domain 0 (1 / 8) bound field

def HasTaylorBounds {Input : Type} [NormedAddCommGroup Input] [NormedSpace ℝ Input]
    {dim : ℕ} (domain : Set (Vec dim)) (field : Input → Vec dim → ℝ) (base : Input) : Prop :=
  ∃ radius constant : ℝ, 0 < radius ∧ 0 < constant ∧
    ∃ derivative : Input → (Input →ₗ[ℝ] (Vec dim → ℝ)),
      (∀ param ∈ Metric.ball base radius,
        ∃ bound : ℝ, Bound domain bound (field param)) ∧
      (∀ param ∈ Metric.ball base radius, ∀ direction,
        Bound domain (constant * ‖direction‖) (derivative param direction)) ∧
      (∀ param ∈ Metric.ball base radius, ∀ next ∈ Metric.ball base radius,
        Bound domain (constant * ‖next - param‖ ^ 2)
          (field next - field param - derivative param (next - param))) ∧
      (∀ param ∈ Metric.ball base radius, ∀ next ∈ Metric.ball base radius, ∀ direction,
        Bound domain (constant * ‖next - param‖ * ‖direction‖)
          (derivative next direction - derivative param direction))

def HasRegularDensity {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb) : Prop :=
  let domain : Set (DivergenceJets.Jet dim) :=
    PhysicalSchauderAtlas.ball dim 3 ×ˢ (Set.Ioo (-(1 / 1024 : ℝ)) (1 / 1024) ×ˢ Set.univ)
  (∀ jet ∈ domain, 0 < PhysicalSchauderAtlas.density chart normal jet) ∧
  ∀ order : ℕ, ContDiffOn ℝ 2
    (fun jet : DivergenceJets.Jet dim =>
      iteratedFDeriv ℝ order
        (fun fiber : ℝ × Vec dim => PhysicalSchauderAtlas.density chart normal (jet.1, fiber))
        jet.2) domain

end Cartan.EulerHolderTaylor
