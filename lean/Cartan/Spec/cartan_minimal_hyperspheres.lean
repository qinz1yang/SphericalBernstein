import Cartan.Defs

namespace Cartan.Spec

/-- For every even k ≥ 4, the round sphere S^{k+5} contains a smooth embedded minimal hypersphere diffeomorphic to S^{k+4}, invariant under SO(3)×O(k), whose two complementary domains are exchanged by σ, and which is not a great sphere; the certified finite inequalities of the release are the hypotheses. -/
def cartan_minimal_hyperspheres : Prop :=
  ∀ (moving : MovingData) (four six : PhysicalCenter), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → angleCeiling moving.profile → quarterNodes moving → physicalNodes moving → integralEnvelope moving → derivativeEnvelope moving → closedChart moving → cylinderGeometry moving → endBarriers moving → (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, inverseBranch moving param ∧ branchNorm moving param) → (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, tailTests moving param high) → (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, movingMatrices moving param high) → SmallChecks 4 four → SmallChecks 6 six → ∀ k : ℕ, Even k → 4 ≤ k → hypersphereExists k

end Cartan.Spec
