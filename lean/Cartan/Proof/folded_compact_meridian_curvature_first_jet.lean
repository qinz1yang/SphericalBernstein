import Cartan.Spec.folded_compact_meridian_curvature_first_jet
import Cartan.Lib.FoldedShapeJetCompactBounds

namespace Cartan.Proof

theorem folded_compact_meridian_curvature_first_jet : Cartan.Spec.folded_compact_meridian_curvature_first_jet := by
  intro moving dim dimension param tube radius positive
  exact FoldedShapeJetCompactBounds.fine_shape_jet_bound tube radius 0

end Cartan.Proof
