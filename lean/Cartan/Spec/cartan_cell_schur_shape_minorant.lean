import Cartan.Defs
import Cartan.Lib.CellSchurMoments

namespace Cartan.Spec

/-- Testing the completed gradient square against the weighted face shapes and eliminating the scalar mean at its positive pivot bounds the local Schur quadratic by the mean-mode energy. -/
def cartan_cell_schur_shape_minorant : Prop :=
  ∀ (mesh : Cartan.Mesh) (cell : Cartan.Cell mesh) (field : Cartan.Field Cartan.Form) (bounds : Cartan.LocalBounds) (height : Cartan.Field ℝ), Cartan.CellSchurMoments.regularCoefficients field → Cartan.LocalBounds.valid bounds cell field → 0 < (Cartan.localSchur bounds cell field).1 → ContDiff ℝ 1 (Function.uncurry height) → Cartan.quadratic (Cartan.localSchur bounds cell field).2 (Cartan.CellSchurMoments.shapeMoments cell height) ≤ Cartan.CellSchurMoments.meanModeEnergy bounds cell field height

end Cartan.Spec
