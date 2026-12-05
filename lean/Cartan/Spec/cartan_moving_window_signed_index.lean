import Cartan.Defs
import Cartan.Lib.FoldedForcingAndIndex

namespace Cartan.Spec

/-- On each certified window the moving area Hessian minus one 256th of the induced energy has at most two negative directions, and the plus shift has a negative two-plane on smooth chamber tests. These are the variational bounds of Proposition 18. -/
def cartan_moving_window_signed_index : Prop :=
  ∀ (moving : Cartan.MovingData), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → Cartan.closedChart moving → ∀ low high : ℝ, Cartan.spectralCase low high → ∀ param ∈ Set.Icc low high, (Cartan.inverseBranch moving param ∧ Cartan.branchNorm moving param) → Cartan.tailTests moving param high → Cartan.movingMatrices moving param high → Cartan.Folded.signedIndexBounds moving param

end Cartan.Spec
