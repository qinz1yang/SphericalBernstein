import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Compact

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Cartan.RoundAreaTransport

theorem measure_eq_on_chart {Src Base : Type*} [MeasurableSpace Src] [MeasurableSpace Base]
    {chart : Src → Base} (he : MeasurableEmbedding chart) (initial moved : Measure Base)
    (coordMass : Measure Src) (weight : Src → ℝ≥0∞) (ratio : Base → ℝ≥0∞)
    (hw : Measurable weight) (hr : Measurable ratio)
    (hi : initial.comap chart = coordMass.withDensity weight)
    (hm : moved.comap chart = coordMass.withDensity (weight * (ratio ∘ chart))) :
    moved.restrict (range chart) = (initial.withDensity ratio).restrict (range chart) := by
  ext piece hpiece
  rw [Measure.restrict_apply hpiece, Measure.restrict_apply hpiece,
    withDensity_apply _ (hpiece.inter he.measurableSet_range), ← he.comap_preimage, hm,
    withDensity_apply _ (he.measurable hpiece)]
  rw [← setLIntegral_withDensity_eq_setLIntegral_mul coordMass hw (hr.comp he.measurable)
    (he.measurable hpiece), ← hi]
  simp only [Function.comp_apply]
  rw [← setLIntegral_map hpiece hr he.measurable,
    he.map_comap, Measure.restrict_restrict hpiece]

theorem measure_eq_of_compact_charts {Base : Type*} [TopologicalSpace Base] [CompactSpace Base]
    [MeasurableSpace Base] {initial moved : Measure Base}
    (hlocal : ∀ point : Base, ∃ chart : Set Base, IsOpen chart ∧ point ∈ chart ∧
      initial.restrict chart = moved.restrict chart) : initial = moved := by
  classical
  choose chart hopen hmem heq using hlocal
  obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover chart hopen
    (fun point _ => mem_iUnion.mpr ⟨point, hmem point⟩)
  have hall : (⋃ idx : (↑cover : Set Base), chart idx.val) = univ := by
    apply eq_univ_of_forall
    intro point
    obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hcover (mem_univ point))
    obtain ⟨hi, hpt⟩ := mem_iUnion.mp hidx
    exact mem_iUnion.mpr ⟨⟨idx, hi⟩, hpt⟩
  have hg := (Measure.restrict_iUnion_congr (s := fun idx : (↑cover : Set Base) => chart idx.val)).2
    (fun idx => heq idx.val)
  simpa only [hall, Measure.restrict_univ] using hg

end Cartan.RoundAreaTransport
