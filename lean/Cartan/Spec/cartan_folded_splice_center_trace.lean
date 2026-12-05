import Cartan.Defs
import Cartan.Lib.FoldedSpliceOrbit
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- The signed center trace extends to a smooth invariant, reflection-odd scalar on the tube source. Its value equals the frozen physical trace for every unit axis, positive matrix shell radius, positive finite slope, label in (0, pi/6), and angular height of absolute value less than 2^-18. -/
def cartan_folded_splice_center_trace : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedSpliceOrbit.RadialLaw param sectionMap → ∀ dim : ℕ, 1 ≤ dim → ∀ forward : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedSpliceOrbit.EquivariantMap dim forward → Cartan.FoldedSpliceOrbit.MeridianLaw param sectionMap forward → Cartan.FoldedSpliceOrbit.HasTubeInverse forward → ∃ trace : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedSpliceOrbit.TraceLaw dim param sectionMap trace

end Cartan.Spec
