import Cartan.Defs
import Cartan.Lib.FoldedSpliceOrbit

namespace Cartan.Spec

/-- For every positive scale, the difference between the smooth signed ambient force and the core has compact support closure contained in the chart image. At source shell radius one and angular height of absolute value less than 2^-20 the force has the prescribed radial interpolation. -/
def cartan_folded_splice_equivariant_cutoff : Prop :=
  ∀ (dim : ℕ) (param scale : ℝ), 0 < param → 0 < scale → ∀ forward : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedSpliceOrbit.EquivariantMap dim forward → Cartan.FoldedSpliceOrbit.HasTubeInverse forward → ∀ trace jac : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedSpliceOrbit.ScalarLaw dim (-1) trace → Cartan.FoldedSpliceOrbit.ScalarLaw dim 1 jac → (∀ point ∈ Cartan.FoldedSpliceOrbit.sourceDomain dim, 0 < jac point) → ∀ core : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim core → ∃ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force ∧ Cartan.FoldedSpliceOrbit.LocalizedCorrection forward core force ∧ Cartan.FoldedSpliceOrbit.Interpolates param scale forward trace jac core force

end Cartan.Spec
