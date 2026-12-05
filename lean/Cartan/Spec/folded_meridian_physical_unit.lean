import Cartan.Defs
import Cartan.Lib.FoldedMeridianPresentation
import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.PolarOrthogonalActions

namespace Cartan.Spec

/-- Every physical value obtained from a closed-chamber presentation is a unit vector. -/
def folded_meridian_physical_unit : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ (rows : Cartan.Folded.BandRows) (beta label : ℝ), beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) → label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∀ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ, Cartan.FoldedMeridianPresentation.image (Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows)) beta label axis rotation ∈ Metric.sphere (0 : Cartan.Vec (dim + 6)) 1

end Cartan.Spec
