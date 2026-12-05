import Cartan.Defs
import Cartan.Lib.RoundGraphDefect

namespace Cartan.Spec

/-- For any C¹ section-valued germ representing the patch defect, its height derivative acts by the spherical Jacobi operator minus the normal derivative of the prescribed force in every patch. -/
def round_graph_defect_height_linearization : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace surface) normal → ContDiff ℝ Cartan.Round.smoothOrder force → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (residual : ℝ × collar.sections 2 → collar.sections 0), ContDiffAt ℝ 1 residual ((time : ℝ), 0) → (∀ᶠ pair : ℝ × collar.sections 2 in nhds ((time : ℝ), 0), Cartan.RoundGraphDefect.HasPatchValues surface normal force pair.1 (collar.rep pair.2) (collar.rep (residual pair))) → Cartan.SignedNormalHolderChart.JacobiAction collar normal force time ((fderiv ℝ residual ((time : ℝ), 0)).comp (ContinuousLinearMap.inr ℝ ℝ (collar.sections 2)))

end Cartan.Spec
