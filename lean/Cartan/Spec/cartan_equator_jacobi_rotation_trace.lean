import Cartan.Defs
import Cartan.Lib.EquatorRotationDensity

namespace Cartan.Spec

/-- At each equator point the frozen chart Jacobi operator on a twice differentiable field equals the sum of its second horizontal rotation derivatives plus the dimension times the field. -/
def cartan_equator_jacobi_rotation_trace : Prop :=
  ∀ (k : ℕ) (field : Cartan.Vec (k + 6) → ℝ) (point : Cartan.Vec (k + 6)), point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k) → ContDiffAt ℝ 2 field point → Cartan.Polar.equatorPatchJacobi k field point = Cartan.Polar.equatorRotationLaplacian k field point + ((k : ℝ) + 4) * field point

end Cartan.Spec
