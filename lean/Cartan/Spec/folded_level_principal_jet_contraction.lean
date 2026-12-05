import Cartan.Defs
import Cartan.Lib.FoldedParallelLevelJet

namespace Cartan.Spec

/-- In a principal frame with the prepared curvature bound the determinant guard returns the actual determinant. Evaluating the trace gives the frozen meridian coefficient, including its specified value at zero. -/
def folded_level_principal_jet_contraction : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param logq label angle : ℝ) (distance : Cartan.AngularCylinder.Point 6 → ℝ) (point : Cartan.AngularCylinder.Point 6), |angle| < 1 / 2 ^ 22 → distance point = angle → let fiber := Cartan.FoldedChamberHessianFiber.dataAt points param logq label; (∀ index : Fin 4, |fiber.curv index| ≤ 6) → Cartan.FoldedParallelLevelJet.PrincipalJet distance point angle fiber → Cartan.FoldedParallelLevelJet.coefficient distance point = Cartan.tubeLevel points param ![logq, label, angle, 0, 0, 0]

end Cartan.Spec
