import Cartan.Defs
import Cartan.Lib.CellSchurMoments
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- For a linear face map, a sum of local block lower bounds and the congruence certificate of their assembled matrix bound the negative index of the test value. -/
def cartan_assembled_face_index_pullback : Prop :=
  ∀ (mesh : Cartan.Mesh) (Space : Type) [AddCommGroup Space] [Module ℝ Space] (blocks : Cartan.Cell mesh → Cartan.SqMat 4) (traces : Space →ₗ[ℝ] Cartan.Coords mesh.faces) (value : Space → ℝ) (count : ℕ), count ≤ mesh.faces → Cartan.lowerInertia (Cartan.assembledFaces blocks) count → (∀ test, (∑ cell : Cartan.Cell mesh, Cartan.quadratic (blocks cell) (Cartan.CellSchurMoments.gatherFaces cell (traces test))) ≤ value test) → Cartan.Spectral.IndexAtMost value count

end Cartan.Spec
