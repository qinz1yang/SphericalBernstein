import Cartan.Spec.spectral_common_projection_of_shifted_counts
import Cartan.Spec.spectral_nonnegative_complement_of_capped_index
import Cartan.Spec.spectral_eigenvector_below_finite_codimension_bound
import Cartan.Spec.spectral_finite_projection_of_eigenvector_extraction
import Cartan.Spec.spectral_lower_trial_saturates_below_projection
import Cartan.Spec.spectral_resolvent_interval_of_finite_below_projection
import Cartan.Spec.spectral_finite_below_projection_unique

namespace Cartan.Glue

theorem spectral_common_projection_of_shifted_counts :
    Cartan.Spec.spectral_nonnegative_complement_of_capped_index →
    Cartan.Spec.spectral_eigenvector_below_finite_codimension_bound →
    Cartan.Spec.spectral_finite_projection_of_eigenvector_extraction →
    Cartan.Spec.spectral_lower_trial_saturates_below_projection →
    Cartan.Spec.spectral_resolvent_interval_of_finite_below_projection →
    Cartan.Spec.spectral_finite_below_projection_unique →
    Cartan.Spec.spectral_common_projection_of_shifted_counts := by
  intro complement eigenvector projection saturate gap unique
  intro Energy _ _ _ operator lower upper count selfAdjoint ordered bracket
  obtain ⟨window, finiteWindow, nonnegative⟩ :=
    complement Energy operator upper count selfAdjoint bracket.1
  obtain ⟨proj, atUpper, finiteRange, rankBound⟩ :=
    projection Energy operator upper count selfAdjoint bracket.1
      (eigenvector Energy operator upper window selfAdjoint finiteWindow nonnegative)
  obtain ⟨rankEq, atLower⟩ :=
    saturate Energy operator proj lower upper count ordered.le atUpper finiteRange rankBound bracket.2
  refine ⟨gap Energy operator proj lower upper selfAdjoint ordered finiteRange atLower atUpper,
    proj, ⟨finiteRange, rankEq, ?_⟩, ?_⟩
  · intro cut bounds
    have antitone (vector : Energy) :
        Antitone (fun point : ℝ => Cartan.Spectral.shiftedValue operator point vector) :=
      fun _ _ bound => sub_le_sub_left (mul_le_mul_of_nonneg_right bound (sq_nonneg ‖vector‖)) _
    exact ⟨atUpper.1, atUpper.2.1,
      fun vector fixed nonzero => (antitone vector bounds.1).trans_lt (atLower.2.2.1 vector fixed nonzero),
      fun vector killed => (atUpper.2.2.2 vector killed).trans (antitone vector bounds.2)⟩
  · rintro other ⟨finiteOther, _, atCuts⟩
    exact unique Energy operator lower other proj selfAdjoint finiteOther finiteRange
      (atCuts lower ⟨le_rfl, ordered.le⟩) atLower

end Cartan.Glue
