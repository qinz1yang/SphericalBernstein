import Cartan.Lib.RoundPatchNormalLine
import Cartan.Lib.PairedUnitFieldCover
import Cartan.Lib.RoundEmbeddedSurface
import Cartan.Lib.RoundSphereSimplyConnected

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.RoundSphereNormalCover

open Round RoundPatchNormalLine

variable {dim : ℕ} {carrier : Set (Space (dim + 2))}

def normalFiber (dim : ℕ) (carrier : Set (Space (dim + 2))) (point : carrier) : Set (Space (dim + 2)) :=
  {vec | ∀ patch : Patch dim _, patch.At carrier point.val → NormalAt patch vec}

theorem has_local_fields (sphere : ∀ vec ∈ carrier, ‖vec‖ = 1) (regular : Regular dim carrier) :
    PairedUnitFieldCover.HasLocalFields (normalFiber dim carrier) := by
  classical
  intro point
  obtain ⟨patch, atPatch⟩ := regular point.val point.property
  obtain ⟨baseEq, domain, hb, param⟩ := atPatch
  obtain ⟨region, hreg, himg⟩ := param.2.2.2.2
  let area : Set carrier := Subtype.val ⁻¹' region
  have ha : point ∈ area := by
    have hit := himg ▸ mem_image_of_mem patch.chart hb
    change point.val ∈ region
    rw [← baseEq]; exact hit.2
  have loc (sample : area) : ∃ coord : domain, patch.chart coord.val = sample.val.val := by
    obtain ⟨coord, inside, hcoord⟩ := himg.symm ▸ (show sample.val.val ∈ carrier ∩ region from ⟨sample.val.property, sample.property⟩)
    exact ⟨⟨coord, inside⟩, hcoord⟩
  choose coords hcoords using loc
  have cCoords : Continuous coords := by
    apply param.2.2.2.1.isInducing.continuous_iff.mpr
    exact (continuous_subtype_val.comp continuous_subtype_val).congr fun sample => (hcoords sample).symm
  let field : area → Space (dim + 2) := fun sample => patchNormal patch.chart (coords sample).val
  have patchAt (sample : area) : (⟨patch.chart, (coords sample).val⟩ : Patch dim _).At carrier sample.val.val :=
    ⟨hcoords sample, domain, (coords sample).property, param⟩
  have hfield (sample : area) := patchNormal_at sphere (patchAt sample)
  refine ⟨area, ha, hreg.preimage continuous_subtype_val, field, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro sample
    have smooth : ContinuousAt (patchNormal patch.chart) (coords sample).val :=
      (smooth_patchNormal sphere (patchAt sample)).continuousAt
    exact smooth.comp (f := fun input => (coords input).val) ((continuous_subtype_val.comp cCoords).continuousAt)
  · intro sample
    have hn : NormalAt (⟨patch.chart, (coords sample).val⟩ : Patch dim _) (field sample) := hfield sample
    refine ⟨norm_ne_zero_iff.mp (hn.1 ▸ one_ne_zero), ?_⟩
    ext vec
    constructor
    · intro every
      exact unit_unique sphere (patchAt sample) hn (every _ (patchAt sample))
    · rintro (rfl | hneg) other ho
      · exact transfer (patchAt sample) ho hn
      · change vec = -field sample at hneg
        rw [hneg]
        have normal := transfer (patchAt sample) ho hn
        exact ⟨by simpa using normal.1, by simp [normal.2.1], fun index => by simp [normal.2.2 index]⟩

theorem exists_smooth_normal [SimplyConnectedSpace carrier] [LocallyPathConnectedSpace carrier]
    (sphere : ∀ vec ∈ carrier, ‖vec‖ = 1) (regular : Regular dim carrier) :
    ∃ normal : Space (dim + 2) → Space (dim + 2), ContinuousOn normal carrier ∧ UnitNormal dim carrier normal := by
  classical
  obtain ⟨field, hc, hf⟩ := PairedUnitFieldCover.exists_section (has_local_fields sphere regular)
  let normal : Space (dim + 2) → Space (dim + 2) := fun vec => if h : vec ∈ carrier then field ⟨vec, h⟩ else 0
  have hnormal (vec) (h : vec ∈ carrier) : normal vec = field ⟨vec, h⟩ := dif_pos h
  have cont : ContinuousOn normal carrier := continuousOn_iff_continuous_restrict.mpr
    (hc.congr fun vec => (hnormal _ vec.property).symm)
  have normalAt {point} {patch : Patch dim _} (atPatch : patch.At carrier point) : NormalAt patch (normal point) := by
    have member : point ∈ carrier := atPatch.1 ▸ atPatch.locally_mem.self_of_nhds
    rw [hnormal point member]
    exact hf ⟨point, member⟩ patch atPatch
  refine ⟨normal, cont, ?_, fun _ _ => normalAt⟩
  intro point patch atPatch
  let value := normal ∘ patch.chart
  let refField := patchNormal patch.chart
  have member := atPatch.locally_mem.self_of_nhds
  have hvalue : ContinuousAt value patch.base := (cont _ member).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨atPatch.smoothAt.continuousAt, atPatch.locally_mem⟩)
  have hr := smooth_patchNormal sphere atPatch
  obtain ⟨_, domain, hb, param⟩ := atPatch
  have alternatives : ∀ᶠ base in 𝓝 patch.base, value base = refField base ∨ value base = -refField base := by
    filter_upwards [param.1.mem_nhds hb] with base hbase
    have near : (⟨patch.chart, base⟩ : Patch dim _).At carrier (patch.chart base) := ⟨rfl, domain, hbase, param⟩
    exact unit_unique sphere near (patchNormal_at sphere near) (normalAt near)
  have distinct : refField patch.base ≠ -refField patch.base := by
    have unit := (patchNormal_at sphere (show patch.At carrier (patch.chart patch.base) from ⟨rfl, domain, hb, param⟩)).1
    intro eq
    have zero : ‖refField patch.base - (-refField patch.base)‖ = 0 := by rw [← eq, sub_self, norm_zero]
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, show ‖refField patch.base‖ = 1 from unit] at zero
    norm_num at zero
  rcases alternatives.self_of_nhds with pos | neg
  · have diff := (hvalue.ne_iff_eventually_ne hr.continuousAt.neg).mp (pos ▸ distinct)
    exact hr.congr_of_eventuallyEq (alternatives.and diff |>.mono fun _ h => h.1.resolve_right h.2)
  · have diff := (hvalue.ne_iff_eventually_ne hr.continuousAt).mp (neg ▸ distinct.symm)
    exact hr.neg.congr_of_eventuallyEq (alternatives.and diff |>.mono fun _ h => h.1.resolve_left h.2)

theorem sphere_embedding_normal {dim : ℕ} (hd : 2 ≤ dim) (embedding : Sphere dim → Sphere (dim + 1))
    (smooth : IsSmoothEmbedding (𝓡 dim) (𝓡 (dim + 1)) ∞ embedding) :
    ∃ normal : Space (dim + 2) → Space (dim + 2), ContinuousOn normal (inSpace (range embedding)) ∧
      UnitNormal dim (inSpace (range embedding)) normal := by
  letI : SimplyConnectedSpace (Sphere dim) := RoundTopology.simplyConnectedSpace_sphere_of_two_le hd
  letI : LocallyPathConnectedSpace (Sphere dim) := ChartedSpace.locallyPathConnectedSpace (Space dim) _
  let lift : Sphere dim → Space (dim + 2) := fun point => (embedding point).val
  have he : IsEmbedding lift := IsEmbedding.subtypeVal.comp smooth.isEmbedding
  have eq : range lift = inSpace (range embedding) := Set.range_comp ..
  let homeo : Sphere dim ≃ₜ inSpace (range embedding) := he.toHomeomorph.trans (Homeomorph.setCongr eq)
  letI : SimplyConnectedSpace (inSpace (range embedding)) := homeo.symm.toHomotopyEquiv.simplyConnectedSpace
  letI : LocallyPathConnectedSpace (inSpace (range embedding)) := homeo.isQuotientMap.locallyPathConnectedSpace
  apply exists_smooth_normal _ (RoundVar.closedSurface_of_embedding dim (Sphere dim) embedding smooth).2.2
  rintro _ ⟨point, _, rfl⟩
  exact mem_sphere_zero_iff_norm.mp point.property

end Cartan.RoundSphereNormalCover
