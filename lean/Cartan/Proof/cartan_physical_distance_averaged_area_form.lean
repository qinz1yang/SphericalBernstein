import Cartan.Spec.cartan_physical_distance_averaged_area_form
import Cartan.Lib.PhysicalAreaIntegratedHessian

noncomputable section

namespace Cartan.Proof

open PhysicalDistanceMassForms PhysicalAreaVariationData PhysicalAreaEnergyIntegrals PhysicalAreaIntegratedHessian

theorem cartan_physical_distance_averaged_area_form : Cartan.Spec.cartan_physical_distance_averaged_area_form := by
  intro dim center normal hdim tube bounds model agrees estimates time height solves gate
  haveI : NeZero dim := ⟨by omega⟩
  let data : Data dim center := ⟨normal, tube, bounds, model, agrees⟩
  refine ⟨form data gate, pairing_symm data gate, diagonal data gate (by omega) estimates, fun test => ?_⟩
  have equality := residual data gate time solves test
  refine ⟨equality, ?_⟩
  change |pairing data height height test| ≤ _
  rw [equality, abs_mul, abs_of_nonneg time.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) time.property.2).trans (trace_load_bound data test)

end Cartan.Proof
