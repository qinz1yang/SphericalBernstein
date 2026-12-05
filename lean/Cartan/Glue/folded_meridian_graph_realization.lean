import Cartan.Spec.folded_meridian_graph_realization
import Cartan.Spec.folded_meridian_presentation_cover
import Cartan.Spec.folded_meridian_presentation_realizes
import Cartan.Spec.folded_meridian_presentation_parameters
import Cartan.Spec.folded_meridian_physical_unit
import Cartan.Spec.folded_meridian_binding_agreement
import Cartan.Spec.folded_meridian_fixed_parameter_agreement

namespace Cartan.Glue

open Cartan.FoldedMeridianPresentation

theorem folded_meridian_graph_realization :
    Cartan.Spec.folded_meridian_presentation_cover →
    Cartan.Spec.folded_meridian_presentation_realizes →
    Cartan.Spec.folded_meridian_presentation_parameters →
    Cartan.Spec.folded_meridian_physical_unit →
    Cartan.Spec.folded_meridian_binding_agreement →
    Cartan.Spec.folded_meridian_fixed_parameter_agreement →
    Cartan.Spec.folded_meridian_graph_realization := by
  classical
  intro cover realizes parameters unit binding agree data dim dimPos param paramPos tube rows
  let physical := Folded.dilatedSection param (Folded.roundSection data rows)
  have outputs (point : Sphere (dim + 4)) : ∃! target : Sphere (dim + 5),
      ∃ beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ∃ label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6),
      ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ∃ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        Presents point beta label axis rotation ∧ target.val = image physical beta label axis rotation := by
    obtain ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, present⟩ := cover dim dimPos point
    refine ⟨⟨image physical beta label axis rotation,
      unit data dim param paramPos tube rows beta label hbeta hlabel axis haxis rotation⟩,
      ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, present, rfl⟩, ?_⟩
    rintro target ⟨otherBeta, hOtherBeta, otherLabel, hOtherLabel, otherAxis, hOtherAxis,
      otherRotation, otherPresent, targetEq⟩
    apply Subtype.ext
    change target.val = image physical beta label axis rotation
    rw [targetEq]
    obtain ⟨rfl, hb | hl⟩ := parameters dim point beta otherBeta label otherLabel
      hbeta hOtherBeta hlabel hOtherLabel axis otherAxis haxis hOtherAxis rotation otherRotation
      present otherPresent
    · subst beta
      have axes : otherAxis = axis := by
        simpa using otherPresent.1.symm.trans present.1
      subst otherAxis
      exact binding data dim param paramPos rows otherLabel label axis otherRotation rotation
    · by_cases hb : beta = 0
      · subst beta
        have axes : otherAxis = axis := by
          simpa using otherPresent.1.symm.trans present.1
        subst otherAxis
        exact binding data dim param paramPos rows otherLabel label axis otherRotation rotation
      · subst otherLabel
        exact agree data dim param rows point beta label hbeta hb hlabel otherAxis axis
          otherRotation rotation otherPresent present
  let lift : Sphere (dim + 4) → Sphere (dim + 5) := fun point => (outputs point).exists.choose
  have graph : FoldedOrbitLift.IsMeridianLift physical lift := by
    intro point target
    constructor
    · rintro rfl
      obtain ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, present, targetEq⟩ :=
        (outputs point).exists.choose_spec
      exact ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, present.1, present.2, targetEq⟩
    · rintro ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, axial, matrix, targetEq⟩
      exact (outputs point).unique (outputs point).exists.choose_spec
        ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, ⟨axial, matrix⟩, targetEq⟩
  refine ⟨lift, graph, Set.Subset.antisymm ?_ ?_⟩
  · rintro target ⟨point, eq⟩
    obtain ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, _, _, targetEq⟩ :=
      (graph point target).mp eq
    exact ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, targetEq⟩
  · rintro target ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, targetEq⟩
    obtain ⟨point, present⟩ := realizes dim beta label axis haxis rotation
    exact ⟨point, (graph point target).mpr
      ⟨beta, hbeta, label, hlabel, axis, haxis, rotation, present.1, present.2, targetEq⟩⟩

end Cartan.Glue
