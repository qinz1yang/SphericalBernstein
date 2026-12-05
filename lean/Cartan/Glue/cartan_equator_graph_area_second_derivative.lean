import Cartan.Spec.cartan_equator_graph_area_second_derivative
import Cartan.Spec.round_patch_hausdorff_area_formula
import Cartan.Spec.cartan_equator_latitude_area_germ
import Cartan.Spec.cartan_equator_compact_integral_second_derivative
import Cartan.Spec.cartan_equator_latitude_density_second_jet
import Cartan.Spec.cartan_equator_jacobi_rotation_trace
import Cartan.Spec.cartan_equator_rotation_green_pairing

namespace Cartan.Glue

theorem cartan_equator_graph_area_second_derivative :
    Cartan.Spec.round_patch_hausdorff_area_formula →
    Cartan.Spec.cartan_equator_latitude_area_germ →
    Cartan.Spec.cartan_equator_compact_integral_second_derivative →
    Cartan.Spec.cartan_equator_latitude_density_second_jet →
    Cartan.Spec.cartan_equator_jacobi_rotation_trace →
    Cartan.Spec.cartan_equator_rotation_green_pairing →
    Cartan.Spec.cartan_equator_graph_area_second_derivative := by
  intro patchArea areaGerm integralDeriv densityJet patchTrace green k height initial smooth
  obtain ⟨finiteArea, areaEq⟩ := areaGerm patchArea k
  let speed := Cartan.Polar.equatorHeightSpeed height
  let density := fun pair : ℝ × Cartan.Vec (k + 6) =>
    Cartan.Polar.equatorGraphDensity k (fun point => height (pair.1, point)) pair.2
  have jet := densityJet k height initial smooth
  have integrated := integralDeriv k density (Cartan.Polar.equatorEnergyDensity k speed) finiteArea
    (fun point member => (jet point member).2.1) (fun point member => (jet point member).2.2)
  have pairing := green k speed (Cartan.Polar.equatorPatchJacobi k speed) finiteArea
    (fun point member => (jet point member).1)
    (fun point member => patchTrace k speed point member (jet point member).1)
  rw [pairing] at integrated
  exact integrated.congr_of_eventuallyEq (areaEq height initial smooth).deriv

end Cartan.Glue
