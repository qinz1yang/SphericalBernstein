import Cartan.Spec.cartan_angular_forcing_weight
import Cartan.Spec.compact_weight_sharp_envelope
import Cartan.Spec.angular_area_differentiate_density
import Cartan.Spec.angular_density_rate_residual_identity
import Cartan.Spec.angular_budget_density_integrable
import Cartan.Spec.angular_test_mass_le_energy
import Cartan.Spec.angular_forcing_weighted_cauchy

namespace Cartan.Glue

theorem cartan_angular_forcing_weight :
    Cartan.Spec.compact_weight_sharp_envelope →
    Cartan.Spec.angular_area_differentiate_density →
    Cartan.Spec.angular_density_rate_residual_identity →
    Cartan.Spec.angular_budget_density_integrable →
    Cartan.Spec.angular_test_mass_le_energy →
    Cartan.Spec.angular_forcing_weighted_cauchy →
    Cartan.Spec.cartan_angular_forcing_weight := by
  rintro ⟨hconstant, hsharp⟩ hdifferentiate hresidual hbudget hmass hcauchy
  refine ⟨hconstant, ?_⟩
  intro scale hscale
  refine ⟨hsharp scale hscale, ?_⟩
  intro surface normal hcompact hreflected _ speed htest
  constructor
  · rw [← hresidual scale hscale surface normal hcompact hreflected speed htest]
    exact hdifferentiate scale hscale surface normal hcompact hreflected speed htest
  · obtain ⟨hbudgetInt, hbudgetNonneg⟩ := hbudget scale hscale surface normal hcompact hreflected
    obtain ⟨hmassInt, hmassLe⟩ := hmass scale hscale surface normal hcompact hreflected speed htest
    apply le_trans _ (mul_le_mul_of_nonneg_left hmassLe hbudgetNonneg)
    apply hcauchy scale hscale _ surface normal hcompact hreflected hbudgetInt speed hmassInt
    intro height component hheight hdisk
    apply (hsharp scale hscale height component hheight hdisk).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconstant.le (Real.sqrt_nonneg _)) (pow_nonneg hheight.1 3)

end Cartan.Glue
