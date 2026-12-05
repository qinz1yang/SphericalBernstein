import Cartan.Defs

namespace Cartan.Spec

/-- For either small axial dimension the checks on its own physical center give a smooth embedded signed minimal sphere distinct from a great sphere, by Proposition 21 and Lemma 20. -/
def cartan_two_physical_normal_graphs : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.SmallChecks k center → Cartan.hypersphereExists k

end Cartan.Spec
