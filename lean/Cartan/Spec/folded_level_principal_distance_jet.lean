import Cartan.Defs
import Cartan.Lib.FoldedParallelLevelJet

namespace Cartan.Spec

/-- Differentiate the signed ray gradient along the meridian and three rotation directions. The resulting angular and mixed Hessian matrices have an orthogonal decomposition in the four principal directions at the offset. -/
def folded_level_principal_distance_jet : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.FoldedParallelLevelJet.SignedFrames param (Cartan.Folded.sectionSlice sectionMap) → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → Cartan.FoldedParallelLevelJet.RayGradient param sectionMap graph.distance → ∀ logq label : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ angle : ℝ, |angle| < 1 / 2 ^ 22 → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ), |time| = Cartan.AngularCylinder.stripTime param (Real.exp logq) → let point : Cartan.AngularCylinder.Point 6 := (time, Cartan.FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label angle); Cartan.FoldedParallelLevelJet.PrincipalJet graph.distance point angle (Cartan.FoldedChamberHessianFiber.dataAt (Cartan.Folded.sectionSlice sectionMap) param logq label)

end Cartan.Spec
