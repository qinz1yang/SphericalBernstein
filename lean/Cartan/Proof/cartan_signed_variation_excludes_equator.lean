import Cartan.Spec.cartan_signed_variation_excludes_equator
import Cartan.Lib.InvariantGreatSphereClassification
import Cartan.Lib.EquatorOddEnergy
import Cartan.Proof.cartan_signed_equator_deformation_normal_graph
import Cartan.Proof.cartan_equator_latitude_area_germ
import Cartan.Proof.cartan_equator_compact_integral_second_derivative
import Cartan.Proof.cartan_equator_latitude_density_second_jet
import Cartan.Proof.round_patch_hausdorff_area_formula

open Filter
open scoped Topology

namespace Cartan.Proof

theorem cartan_signed_variation_excludes_equator : Cartan.Spec.cartan_signed_variation_excludes_equator := by
  intro dim minDim surface invariant
  have classify := Polar.invariant_greatSphere_eq_equator minDim invariant
  refine ⟨classify, ?_⟩
  intro _ _ _ negative great
  rw [classify great] at negative
  obtain ⟨family, signed, value, below, actual⟩ := negative
  obtain ⟨height, initial, smooth, test, surfaces⟩ := cartan_signed_equator_deformation_normal_graph dim family signed
  obtain ⟨finite, areaGerm⟩ := cartan_equator_latitude_area_germ round_patch_hausdorff_area_formula dim
  let speed := Polar.equatorHeightSpeed height
  let density := fun pair : ℝ × Vec (dim + 6) =>
    Polar.equatorGraphDensity dim (fun point => height (pair.1, point)) pair.2
  have jet := cartan_equator_latitude_density_second_jet dim height initial smooth
  have integrated := cartan_equator_compact_integral_second_derivative dim density (Polar.equatorEnergyDensity dim speed)
    finite (fun point member => (jet point member).2.1) (fun point member => (jet point member).2.2)
  have areaEq := (surfaces.fun_comp (fun moved => (Cartan.area (dim := dim) moved).toReal)).trans
    (areaGerm height initial smooth)
  have identified := actual.unique (integrated.congr_of_eventuallyEq areaEq.deriv)
  have nonnegative := Polar.equator_energy_nonneg speed finite test
    (fun point member => (jet point member).1.of_le (by norm_num))
  exact below.not_ge (identified ▸ nonnegative)

end Cartan.Proof
