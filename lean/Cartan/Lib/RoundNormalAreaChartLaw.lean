import Cartan.Lib.RoundNormalAreaElement
import Cartan.Spec.round_patch_hausdorff_area_formula

noncomputable section

open Set MeasureTheory Topology Cartan.Round Cartan.Axial
open scoped ENNReal

namespace Cartan.RoundAreaTransport

theorem chart_comap_density {dim amb : ℕ} {Base : Type*} [MeasurableSpace Base]
    {dom : Set (Space dim)} (hdom : MeasurableSet dom) {embed : Base → Space amb}
    (he : MeasurableEmbedding embed) {param : dom → Base} (hp : MeasurableEmbedding param)
    {chart : Space dim → Space amb} (hcomp : ∀ val : dom, embed (param val) = chart val)
    {dimension normalization : ℝ} (hchart : ∀ piece : Set (Space dim), MeasurableSet piece →
      piece ⊆ dom → μH[dimension] (chart '' piece) =
        ∫⁻ val in piece, ENNReal.ofReal (normalization * areaElement chart val)) :
    ((μH[dimension] : Measure (Space amb)).comap embed).comap param =
      (volume.comap (Subtype.val : dom → Space dim)).withDensity
        (fun val => ENNReal.ofReal (normalization * areaElement chart val.val)) := by
  ext piece hm
  rw [hp.comap_apply, he.comap_apply, withDensity_apply _ hm,
    setLIntegral_subtype hdom piece (fun val => ENNReal.ofReal (normalization * areaElement chart val))]
  have himage : embed '' (param '' piece) = chart '' ((Subtype.val : dom → Space dim) '' piece) := by
    simp only [image_image, hcomp]
  rw [himage]
  exact hchart _ ((MeasurableEmbedding.subtype_coe hdom).measurableSet_image.mpr hm)
    (Subtype.coe_image_subset _ _)

theorem chart_openEmbedding {dim amb : ℕ} {carrier : Set (Space amb)} {chart : Space dim → Space amb}
    {dom : Set (Space dim)} (hc : ParametrizesOn carrier chart dom)
    (hmem : ∀ val ∈ dom, chart val ∈ carrier) :
    IsOpenEmbedding (fun val : dom => (⟨chart val, hmem val val.2⟩ : carrier)) := by
  let param := fun val : dom => (⟨chart val, hmem val val.2⟩ : carrier)
  obtain ⟨_, _, _, hchart, region, hopen, himage⟩ := hc
  have he : IsEmbedding param := (IsEmbedding.of_comp_iff (g := Subtype.val) .subtypeVal).mp hchart
  have hrange : range param = (Subtype.val : carrier → Space amb) ⁻¹' region := by
    ext pt
    constructor
    · rintro ⟨val, rfl⟩
      have hval : chart val ∈ chart '' dom := mem_image_of_mem chart val.2
      rw [himage] at hval
      exact hval.2
    · intro hpt
      have hval : pt.val ∈ chart '' dom := himage.symm ▸ ⟨pt.2, hpt⟩
      obtain ⟨val, hv, heq⟩ := hval
      exact ⟨⟨val, hv⟩, Subtype.ext heq⟩
  exact ⟨he, hrange ▸ hopen.preimage continuous_subtype_val⟩

end Cartan.RoundAreaTransport
