import Cartan.Defs
import Cartan.Proof.cartan_minimal_hyperspheres

namespace Cartan

theorem cartan_minimal_hyperspheres_final :
    ∀ (moving : MovingData) (four six : PhysicalCenter), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → angleCeiling moving.profile → quarterNodes moving → physicalNodes moving → integralEnvelope moving → derivativeEnvelope moving → closedChart moving → cylinderGeometry moving → endBarriers moving → (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, inverseBranch moving param ∧ branchNorm moving param) → (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, tailTests moving param high) → (∀ low high, spectralCase low high → ∀ param ∈ Set.Icc low high, movingMatrices moving param high) → SmallChecks 4 four → SmallChecks 6 six → ∀ k : ℕ, Even k → 4 ≤ k → hypersphereExists k :=
  Cartan.Proof.cartan_minimal_hyperspheres

end Cartan

#print axioms Cartan.cartan_minimal_hyperspheres_final
