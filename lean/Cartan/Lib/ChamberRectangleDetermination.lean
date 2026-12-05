import Cartan.Lib.PhysicalAreaChamberMeasure

open MeasureTheory Set

namespace Cartan.ChamberRectangleDetermination

open PhysicalChamberForms PhysicalAreaChamberMeasure

theorem measure_ext {left right : Measure Site} [IsFiniteMeasure left]
    (agree : ∀ betaLo betaHi labelLo labelHi : ℝ, betaLo < betaHi → labelLo < labelHi →
      let rect := Ioo betaLo betaHi ×ˢ Ioo labelLo labelHi
      rect ⊆ chamber → left (Subtype.val ⁻¹' rect) = right (Subtype.val ⁻¹' rect)) :
    left = right := by
  have allRect (betaLo betaHi labelLo labelHi : ℝ)
      (inside : Ioo betaLo betaHi ×ˢ Ioo labelLo labelHi ⊆ chamber) :
      left (Subtype.val ⁻¹' (Ioo betaLo betaHi ×ˢ Ioo labelLo labelHi)) =
        right (Subtype.val ⁻¹' (Ioo betaLo betaHi ×ˢ Ioo labelLo labelHi)) := by
    by_cases beta : betaLo < betaHi
    · by_cases label : labelLo < labelHi
      · exact agree _ _ _ _ beta label inside
      · simp [Ioo_eq_empty label]
    · simp [Ioo_eq_empty beta]
  have clip (region : Set (ℝ × ℝ)) : (Subtype.val ⁻¹' region : Set Site) =
      Subtype.val ⁻¹' (region ∩ chamber) := by
    ext site
    exact ⟨fun member => ⟨member, site.property⟩, And.left⟩
  have whole : (Subtype.val ⁻¹' chamber : Set Site) = univ := by ext site; simp
  have basis := isTopologicalBasis_subtype
    (Real.isTopologicalBasis_Ioo_rat.prod Real.isTopologicalBasis_Ioo_rat) (· ∈ chamber)
  apply ext_of_generate_finite _ ((BorelSpace.measurable_eq (α := Site)).trans basis.borel_eq_generateFrom)
    ((Real.isPiSystem_Ioo_rat.prod Real.isPiSystem_Ioo_rat).comap Subtype.val)
  · rintro _ ⟨_, ⟨horizontal, hh, vertical, hv, rfl⟩, rfl⟩
    simp only [mem_iUnion, mem_singleton_iff] at hh hv
    obtain ⟨betaLo, betaHi, _, rfl⟩ := hh
    obtain ⟨labelLo, labelHi, _, rfl⟩ := hv
    rw [clip (Ioo (betaLo : ℝ) betaHi ×ˢ Ioo (labelLo : ℝ) labelHi)]
    have inside : (Ioo (betaLo : ℝ) betaHi ×ˢ Ioo (labelLo : ℝ) labelHi) ∩ chamber ⊆ chamber :=
      inter_subset_right
    simp only [chamber, prod_inter_prod, Ioo_inter_Ioo] at inside ⊢
    exact allRect _ _ _ _ inside
  · rw [← whole]
    exact allRect _ _ _ _ Subset.rfl

end Cartan.ChamberRectangleDetermination
