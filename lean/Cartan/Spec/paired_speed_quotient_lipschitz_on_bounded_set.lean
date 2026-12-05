import Cartan.Defs

namespace Cartan.Spec

/-- On a bounded parameter set, division of a sampled Lipschitz scalar by the pairing of two sampled Lipschitz vectors preserves Lipschitz regularity when the pairing has a positive absolute lower bound. -/
def paired_speed_quotient_lipschitz_on_bounded_set : Prop :=
  ∀ (amb : ℕ) (domain : Set (ℝ × ℝ)), Bornology.IsBounded domain → ∀ (carrier : Set (Cartan.Vec amb)) (samples : ℝ × ℝ → Cartan.Vec amb × Cartan.Vec amb) (normal : Cartan.Vec amb → Cartan.Vec amb) (speed : Cartan.Vec amb → ℝ) (values : ℝ × ℝ → ℝ), Set.MapsTo (fun site => (samples site).1) domain carrier → ∀ (sampleLip normalLip speedLip : NNReal), LipschitzOnWith sampleLip samples domain → LipschitzOnWith normalLip normal carrier → LipschitzOnWith speedLip speed carrier → ∀ lower : ℝ, 0 < lower → (∀ site ∈ domain, lower ≤ |inner ℝ (samples site).2 (normal (samples site).1)|) → (∀ site ∈ domain, speed (samples site).1 = values site * inner ℝ (samples site).2 (normal (samples site).1)) → ∃ constant : NNReal, LipschitzOnWith constant values domain

end Cartan.Spec
