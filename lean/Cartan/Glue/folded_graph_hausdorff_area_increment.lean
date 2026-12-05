import Cartan.Spec.folded_graph_hausdorff_area_increment
import Cartan.Spec.folded_odd_test_area_window
import Cartan.Spec.positive_dimensional_finite_meridian_mass
import Cartan.Spec.folded_log_meridian_window_geometry
import Cartan.Spec.folded_signed_window_area_excision
import Cartan.Spec.folded_log_window_contact_mass
import Cartan.Spec.folded_contact_increment_on_window

open Filter MeasureTheory Topology

namespace Cartan.Glue

open Folded FoldedChamberAreaPath FoldedEndpointOrbits SharpContinuation

theorem folded_graph_hausdorff_area_increment :
    Cartan.Spec.folded_odd_test_area_window →
    Cartan.Spec.positive_dimensional_finite_meridian_mass →
    Cartan.Spec.folded_log_meridian_window_geometry →
    Cartan.Spec.folded_signed_window_area_excision →
    Cartan.Spec.folded_log_window_contact_mass →
    Cartan.Spec.folded_contact_increment_on_window →
    Cartan.Spec.folded_graph_hausdorff_area_increment := by
  intro chooseWindow orbitLaw geometry excision densityLaw localize dim large
  let param := parameter dim
  have positive : 0 < param := by
    have denom : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr denom)
  let radialFactor := param ^ 2 * Real.sqrt param
  have radialPos : 0 < radialFactor := mul_pos (sq_pos_of_pos positive) (Real.sqrt_pos.mpr positive)
  obtain ⟨orbitFactor, orbitPos, massFormula⟩ := orbitLaw dim (by omega)
  refine ⟨2 * orbitFactor * radialFactor / 3, by positivity, ?_⟩
  intro moving
  dsimp only
  intro tube rows cap buffer height continuous smooth odd bound finite test
  let sectionMap := roundSection moving rows
  let varied := oddLine height test
  have zeroLine : varied 0 = height := by
    funext time label
    simp [varied, oddLine]
  have wide : ∀ time label, label ∈ labels → |height time label| ≤ 1 / 2 ^ 18 :=
    fun time label valid => (bound time label valid).trans (by norm_num)
  obtain ⟨window, cover, near⟩ := chooseWindow height test smooth bound
  let density := lineDensity param sectionMap height test
  let massAt := fun amp => area (positiveSamples dim (window.chart param sectionMap (varied amp)))
  have compute (amp : ℝ) (regular : ChamberSmooth (varied amp))
      (small : ∀ time label, label ∈ labels → |varied amp time label| ≤ 1 / 2 ^ 18) :
      massAt amp < ⊤ ∧ IntegrableOn (density amp) window.sites ∧
        (massAt amp).toReal = orbitFactor * (radialFactor * window.integral (density amp)) := by
    obtain ⟨chartRegular, distinct⟩ := geometry dim moving param positive tube rows cap buffer
      (varied amp) regular small window
    obtain ⟨chartInt, densityInt, integralEq⟩ := densityLaw dim large moving tube rows cap buffer
      height smooth test amp window small
    obtain ⟨massFinite, massEq⟩ := massFormula _ chartRegular distinct chartInt
    exact ⟨massFinite, densityInt, massEq.trans (congrArg (orbitFactor * ·) integralEq)⟩
  have base := compute 0 (zeroLine.symm ▸ smooth) (zeroLine.symm ▸ wide)
  filter_upwards [near] with amp admissible
  have changed := compute amp admissible.1 admissible.2
  have baseFinite : area (positiveSamples dim (window.chart param sectionMap height)) < ⊤ := by
    simpa only [massAt, zeroLine] using base.1
  have areaDelta : (area (graphRange dim sectionMap (varied amp))).toReal -
      (area (graphRange dim sectionMap height)).toReal = 2 * ((massAt amp).toReal - (massAt 0).toReal) := by
    simpa only [massAt, zeroLine] using excision dim large moving tube rows cap buffer height
      continuous odd wide finite test window cover amp admissible.2 baseFinite changed.1
  have increment := localize param sectionMap height test window cover amp changed.2.1 base.2.1
  change (area (graphRange dim sectionMap (varied amp))).toReal =
    (area (graphRange dim sectionMap height)).toReal +
      (2 * orbitFactor * radialFactor / 3) * contactIncrement param sectionMap height test amp
  rw [increment]
  rw [changed.2.2, base.2.2] at areaDelta
  change (area (graphRange dim sectionMap (varied amp))).toReal =
    (area (graphRange dim sectionMap height)).toReal +
      (2 * orbitFactor * radialFactor / 3) * (3 * (window.integral (density amp) - window.integral (density 0)))
  linear_combination areaDelta

end Cartan.Glue
