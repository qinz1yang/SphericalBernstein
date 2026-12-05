import Cartan.Defs
import Cartan.Lib.FoldedSpliceOrbit

namespace Cartan.Spec

/-- An equivariant map with the stated angular parallels and section buffer is a diffeomorphism from its source onto an open image. Its inverse recovers the full axial vector, matrix and signed height. -/
def cartan_folded_splice_orbit_inverse : Prop :=
  ∀ (dim : ℕ), 1 ≤ dim → ∀ (param : ℝ), 0 < param → ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ forward : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedSpliceOrbit.EquivariantMap dim forward → Cartan.FoldedSpliceOrbit.MeridianLaw param sectionMap forward → Cartan.FoldedSpliceOrbit.HasTubeInverse forward

end Cartan.Spec
