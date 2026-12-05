import Cartan.Spec.folded_compact_wall_orbit_curvature_jet
import Cartan.Lib.FoldedWindowCurvatureBounds

namespace Cartan.Proof

theorem folded_compact_wall_orbit_curvature_jet : Cartan.Spec.folded_compact_wall_orbit_curvature_jet := by
  intro moving dim dimension param tube radius positive
  exact FoldedWindowCurvatureBounds.compact_curvature_jet_bound tube radius (2 : Fin 3).succ

end Cartan.Proof
