import Cartan.Defs
import Cartan.Lib.FoldedSpliceOrbit

namespace Cartan.Spec

/-- The angular Jacobian extends to a positive smooth invariant, reflection-even scalar on the tube source. It equals the product of the four frozen stretches for every unit axis, positive matrix shell radius, positive finite slope, label in (0, pi/6), and angular height of absolute value less than 2^-18. -/
def cartan_folded_splice_parallel_jacobian : Prop :=
  ∀ dim : ℕ, 1 ≤ dim → ∀ param : ℝ, 0 < param → ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ forward : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedSpliceOrbit.EquivariantMap dim forward → Cartan.FoldedSpliceOrbit.MeridianLaw param sectionMap forward → Cartan.FoldedSpliceOrbit.HasTubeInverse forward → ∃ jac : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedSpliceOrbit.JacobianLaw dim param sectionMap jac

end Cartan.Spec
