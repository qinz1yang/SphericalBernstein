import Cartan.Defs
import Cartan.Lib.FoldedMeridianPresentation
import Cartan.Lib.PolarDiagonalRecovery
import Cartan.Lib.PolarOrthogonalActions

namespace Cartan.Spec

/-- Presentations of the same source point agree in latitude and, away from the binding, in chamber label. -/
def folded_meridian_presentation_parameters : Prop :=
  ∀ (dim : ℕ) (point : Cartan.Sphere (dim + 4)) (beta otherBeta label otherLabel : ℝ), beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) → otherBeta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) → label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) → otherLabel ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) → ∀ (axis otherAxis : Cartan.Vec dim), ‖axis‖ = 1 → ‖otherAxis‖ = 1 → ∀ (rotation otherRotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ), Cartan.FoldedMeridianPresentation.Presents point beta label axis rotation → Cartan.FoldedMeridianPresentation.Presents point otherBeta otherLabel otherAxis otherRotation → beta = otherBeta ∧ (beta = 0 ∨ label = otherLabel)

end Cartan.Spec
