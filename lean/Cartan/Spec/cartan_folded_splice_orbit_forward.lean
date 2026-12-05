import Cartan.Defs
import Cartan.Lib.FoldedSpliceOrbit
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- Use the radial inverse to lift the angular parallels to a smooth equivariant map of axial vectors, nonzero matrices and signed heights. Its prescribed meridian values include zero axial vector and repeated eigenvalues. -/
def cartan_folded_splice_orbit_forward : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedSpliceOrbit.RadialLaw param sectionMap → ∀ dim : ℕ, 1 ≤ dim → ∃ forward : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedSpliceOrbit.EquivariantMap dim forward ∧ Cartan.FoldedSpliceOrbit.MeridianLaw param sectionMap forward

end Cartan.Spec
