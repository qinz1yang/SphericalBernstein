import Cartan.Spec.cartan_moving_buffered_tube_and_estimates
import Cartan.Spec.cartan_folded_signed_slice_chart
import Cartan.Spec.cartan_folded_meridian_pointwise
import Cartan.Spec.cartan_signed_short_chord_support
import Cartan.Spec.cartan_signed_far_chord_support
import Cartan.Spec.cartan_folded_metric_force_jet
import Cartan.Spec.cartan_contact_drop_of_amplitude_margin

namespace Cartan.Glue

theorem cartan_moving_buffered_tube_and_estimates :
    Cartan.Spec.cartan_folded_signed_slice_chart →
    Cartan.Spec.cartan_folded_meridian_pointwise →
    Cartan.Spec.cartan_signed_short_chord_support →
    Cartan.Spec.cartan_signed_far_chord_support →
    Cartan.Spec.cartan_folded_metric_force_jet →
    Cartan.Spec.cartan_contact_drop_of_amplitude_margin →
    Cartan.Spec.cartan_moving_buffered_tube_and_estimates := by
  intro signedSection meridian shortChord farChord forceJet contactDrop
  intro moving chart geometry ends param allowed
  have geo : Cartan.geoParams param := by
    rcases allowed with interval | isolated
    · exact Or.inl ⟨interval.1, interval.2.trans (by norm_num)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at isolated
      rcases isolated with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨by norm_num, le_rfl⟩
      · exact Or.inl ⟨by norm_num, by norm_num⟩
  have geometryAt := geometry param geo
  let points := Cartan.angularSlice moving param
  have atZero := fun (logq label : ℝ) (hlabel : label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6)) =>
    geometryAt logq label 0 hlabel (by norm_num)
  have boundsAt := fun (logq label : ℝ) (hlabel : label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6)) =>
    meridian moving param logq label (atZero logq label hlabel).1 (atZero logq label hlabel).2.2
  refine ⟨⟨chart param geo, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro logq label height hlabel hheight
    have bounds := (boundsAt logq label hlabel).1
    exact ⟨(geometryAt logq label height hlabel hheight).1, bounds.2.2, bounds.2.1⟩
  · intro logq
    have signed := signedSection moving param chart geo logq
    have far := farChord points param logq signed (fun label hlabel => (atZero logq label hlabel).1)
    refine ⟨far.1, ?_⟩
    intro foot hfoot other hother
    by_cases near : |other - foot| ≤ 1 / 64
    · apply shortChord points param logq signed ?_ foot hfoot other hother near
      intro label hlabel
      have bounds := boundsAt logq label hlabel
      exact ⟨bounds.1.1, bounds.1.2.1, bounds.2.1⟩
    · exact far.2 foot hfoot other hother (lt_of_not_ge near)
  · intro logq label height hlabel hheight
    exact (geometryAt logq label height hlabel hheight).2.1
  · intro logq label hlabel
    exact (boundsAt logq label hlabel).2
  · intro logq label height hlabel hheight
    exact forceJet moving param _ (geometryAt logq label height hlabel hheight).2.2
  · intro logq label amp hlabel hamp
    constructor
    · intro onLeft
      apply contactDrop moving param logq label amp _ hamp
      intro scale hscale
      exact (ends param allowed logq label scale hlabel hscale).1 onLeft
    · intro onRight
      apply contactDrop moving param logq label amp _ hamp
      intro scale hscale
      exact (ends param allowed logq label scale hlabel hscale).2 onRight

end Cartan.Glue
