import Cartan.Spec.physical_distance_localized_energy_limit_holder_trace
import Cartan.Spec.physical_weak_trace_localizes_holder_load
import Cartan.Spec.physical_weak_trace_chart_sobolev_completion
import Cartan.Spec.physical_weak_trace_ball_pairing_limit
import Cartan.Spec.physical_weak_trace_ball_interior_schauder
import Cartan.Spec.physical_weak_trace_signed_atlas_extension
import Cartan.Spec.physical_weak_trace_cover_energy_recovery

open scoped ContDiff

namespace Cartan.Glue

open PhysicalSchauderAtlas (ball)
open PhysicalWeakTraceLimit

theorem physical_distance_localized_energy_limit_holder_trace :
    Spec.physical_weak_trace_localizes_holder_load →
    Spec.physical_weak_trace_chart_sobolev_completion →
    Spec.physical_weak_trace_ball_pairing_limit →
    Spec.physical_weak_trace_ball_interior_schauder →
    Spec.physical_weak_trace_signed_atlas_extension →
    Spec.physical_weak_trace_cover_energy_recovery →
    Spec.physical_distance_localized_energy_limit_holder_trace := by
  intro localize complete pairing schauder extend recover dim center normal _ tube atlas form strong rhs sequence
    atlasEnergy localization signed holder cauchy weak
  have localData (patchIndex : Fin atlas.count) : ∃ (representative : Vec (dim + 4) → ℝ),
      (∃ constant, EllipticRegularity.HolderJetBound (ball (dim + 4) (3 / 2)) 2 (1 / 8)
        constant representative) ∧
      ConvergesOnBall 1 (fun index => (sequence index).val ∘ (atlas.patch patchIndex).chart)
        representative (gradient representative) := by
    obtain ⟨coeff, load, bound, _, loadHolder, actionLimit⟩ :=
      localize dim center atlas form rhs sequence localization signed holder weak patchIndex
    obtain ⟨value, derivative, pair, converges⟩ :=
      complete dim center atlas sequence atlasEnergy cauchy patchIndex
    have regular (index : ℕ) : ContDiffOn ℝ 1
        ((sequence index).val ∘ (atlas.patch patchIndex).chart) (ball (dim + 4) 3) := by
      exact ((sequence index).property.1.of_le (by norm_num)).comp_contDiffOn
        ((atlas.patch patchIndex).regular.of_le (by norm_num))
    have equation := pairing (dim + 4) coeff load value derivative _ regular pair
      (converges 2 le_rfl) actionLimit
    obtain ⟨representative, constant, localHolder, value_eq, derivative_eq⟩ :=
      schauder (dim + 4) (by omega) coeff load value derivative bound loadHolder pair equation
    have subset : ball (dim + 4) 1 ⊆ ball (dim + 4) (3 / 2) :=
      Metric.ball_subset_ball (by norm_num)
    exact ⟨representative, ⟨constant, localHolder⟩, (converges 1 (by norm_num)).congr_ae
      (MeasureTheory.ae_restrict_of_ae_restrict_of_subset subset value_eq)
      (MeasureTheory.ae_restrict_of_ae_restrict_of_subset subset derivative_eq)⟩
  choose localValue localProperties using localData
  have localLimit := fun patchIndex => (localProperties patchIndex).2
  obtain ⟨field, bound, fieldSigned, fieldHolder, agrees⟩ :=
    extend dim center normal atlas sequence localValue tube
      (fun patchIndex => (localProperties patchIndex).1) localLimit
  exact recover dim center atlas strong sequence localValue field bound atlasEnergy
    fieldSigned fieldHolder agrees localLimit

end Cartan.Glue
