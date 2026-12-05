import Cartan.Defs
import Cartan.Lib.MovingWindowForms

namespace Cartan.Spec

/-- On a certified inverse branch both shifted densities are continuous on the open chamber for fixed jets and bounded there by a constant times the squared jet norm in cylinder time. -/
def cartan_cylinder_shifted_coefficient_control : Prop :=
  ∀ (moving : Cartan.MovingData), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → Cartan.closedChart moving → ∀ low high : ℝ, Cartan.spectralCase low high → ∀ param ∈ Set.Icc low high, (Cartan.inverseBranch moving param ∧ Cartan.branchNorm moving param) → Cartan.MovingWindowForms.coefficientControl moving param (-1/256) ∧ Cartan.MovingWindowForms.coefficientControl moving param (1/256)

end Cartan.Spec
