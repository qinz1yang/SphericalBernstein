import Cartan.Spec.cartan_physical_short_graph_geometry
import Cartan.Lib.PhysicalShortGraphFocal
import Cartan.Lib.PhysicalShortGraphCollar

namespace Cartan.Proof

theorem cartan_physical_short_graph_geometry : Cartan.Spec.cartan_physical_short_graph_geometry := by
  intro dim center normal height cases base bounds tube short
  have symmetry := PhysicalShortGraphSymmetry.invariant_graph tube short
  exact ⟨symmetry, PhysicalShortGraphCollar.exchanges_graph tube short,
    PhysicalShortGraphFocal.not_great (by omega) base bounds tube short symmetry⟩

end Cartan.Proof
