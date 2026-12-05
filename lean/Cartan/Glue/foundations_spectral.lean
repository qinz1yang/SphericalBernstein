import Cartan.Spec.foundations_spectral
import Cartan.Spec.spectral_riesz_on_energy_completion
import Cartan.Spec.spectral_signed_strip_trial_density
import Cartan.Spec.spectral_inertia_of_diagonal_minorant
import Cartan.Spec.spectral_dense_face_and_trial_comparisons
import Cartan.Spec.spectral_common_projection_of_shifted_counts
import Cartan.Spec.spectral_gap_inverse_and_projection_stability
import Cartan.Spec.spectral_compact_mass_resolvent_minmax
import Cartan.Spec.spectral_transport_signed_comparisons

namespace Cartan.Glue

theorem foundations_spectral :
    Cartan.Spec.spectral_riesz_on_energy_completion →
    Cartan.Spec.spectral_signed_strip_trial_density →
    Cartan.Spec.spectral_inertia_of_diagonal_minorant →
    Cartan.Spec.spectral_dense_face_and_trial_comparisons →
    Cartan.Spec.spectral_common_projection_of_shifted_counts →
    Cartan.Spec.spectral_gap_inverse_and_projection_stability →
    Cartan.Spec.spectral_compact_mass_resolvent_minmax →
    Cartan.Spec.spectral_transport_signed_comparisons →
    Cartan.Spec.foundations_spectral :=
  fun _ _ _ _ _ _ _ _ => True.intro

end Cartan.Glue
