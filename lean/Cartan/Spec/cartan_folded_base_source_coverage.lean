import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- Every source point in positive axial dimension is a closed ordered sample for some oriented diagonalizing frame and unit axial vector. -/
def cartan_folded_base_source_coverage : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ foot : Cartan.Sphere (k + 4), ∃ beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∃ label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6), ∃ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (axis : Cartan.Vec k), ‖axis‖ = 1 ∧ foot.val = Cartan.PhysicalSignedTube.sourceSample rotation axis beta label

end Cartan.Spec
