import Cartan.Spec.cartan_signed_equator_deformation_normal_graph
import Cartan.Lib.EquatorDeformationLatitude
import Cartan.Lib.EquatorGraphHeightSpeed

namespace Cartan.Proof

theorem cartan_signed_equator_deformation_normal_graph : Cartan.Spec.cartan_signed_equator_deformation_normal_graph := by
  intro dim family hdef
  obtain ⟨height, hzero, hsmooth, hgraph⟩ := Polar.Latitude.deformation_height hdef
  exact ⟨height, hzero, hsmooth, Polar.Latitude.signed_graph_speed hdef hzero hsmooth hgraph, hgraph⟩

end Cartan.Proof
