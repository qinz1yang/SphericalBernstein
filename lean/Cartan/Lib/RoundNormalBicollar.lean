import Cartan.Lib.RoundNormalPatchShell
import Cartan.Lib.RoundCompactShellShrink

noncomputable section

open Set Metric Topology
open scoped InnerProductSpace

namespace Cartan.Round

private theorem lift_open_patch {param foot ambient : Type*} [TopologicalSpace param]
    [TopologicalSpace foot] [TopologicalSpace ambient] {chart : param → ambient}
    {incl : foot → ambient} (hc : IsEmbedding chart) (hi : IsEmbedding incl)
    {region : Set ambient} (hreg : IsOpen region) (himage : range chart = range incl ∩ region) :
    ∃ lift : param → foot, IsOpenEmbedding lift ∧ ∀ coord, incl (lift coord) = chart coord := by
  have hex (coord : param) : chart coord ∈ range incl := (himage ▸ mem_range_self coord).1
  choose lift hlift using hex
  have hcomp : incl ∘ lift = chart := funext hlift
  have hemb := hi.of_comp_iff.mp (hcomp.symm ▸ hc)
  have hset : range lift = incl ⁻¹' region := by
    ext point
    constructor
    · rintro ⟨coord, rfl⟩
      change incl (lift coord) ∈ region
      rw [hlift]
      exact (himage ▸ mem_range_self coord).2
    · intro hpoint
      have hm : incl point ∈ range chart := himage.symm ▸ ⟨mem_range_self point, hpoint⟩
      obtain ⟨coord, hcoord⟩ := hm
      exact ⟨coord, hi.injective ((hlift coord).trans hcoord)⟩
  exact ⟨lift, ⟨hemb, hset ▸ hreg.preimage hi.continuous⟩, hlift⟩

private theorem normalShell_local_on_surface {dim : ℕ} {surface : Set (Cartan.Sphere (dim + 1))}
    {normal : Space (dim + 2) → Space (dim + 2)} (hs : ClosedSurface dim surface)
    (hn : UnitNormal dim (inSpace surface) normal) :
    IsLocalHomeomorphOn (fun z : surface × ℝ × ℝ =>
      normalShell z.1.val.val (normal z.1.val.val) z.2) (univ ×ˢ ({0} : Set (ℝ × ℝ))) := by
  let incl := fun point : surface => point.val.val
  have hi : IsEmbedding incl := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let shell := fun z : surface × ℝ × ℝ => normalShell (incl z.1) (normal (incl z.1)) z.2
  rintro ⟨point, times⟩ ⟨_, hzero⟩
  change times = 0 at hzero
  subst times
  obtain ⟨patch, hp⟩ := hs.2.2 (incl point) ⟨point.val, point.property, rfl⟩
  have chartLocal := normalShell_chart_local hn hp
  obtain ⟨hbase, domain, hb, hopen, _, _, hchart, region, hreg, himage⟩ := hp
  let basePoint : domain := ⟨patch.base, hb⟩
  have him : range (fun coord : domain => patch.chart coord.val) = range incl ∩ region := by
    rw [range_comp', Subtype.range_coe, himage]
    congr 1
    simp only [incl, range_comp' Subtype.val (Subtype.val : surface → _), Subtype.range_coe, inSpace]
  obtain ⟨param, hparam, hcoord⟩ := lift_open_patch hchart hi hreg him
  let paramProd := Prod.map param (id : ℝ × ℝ → ℝ × ℝ)
  let intoChart := Prod.map (Subtype.val : domain → Space dim) (id : ℝ × ℝ → ℝ × ℝ)
  have hprod : IsOpenEmbedding paramProd := hparam.prodMap IsOpenEmbedding.id
  have hinto : IsOpenEmbedding intoChart := hopen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hident : shell ∘ paramProd = (fun z : Space dim × ℝ × ℝ =>
      normalShell (patch.chart z.1) (normal (patch.chart z.1)) z.2) ∘ intoChart := by
    funext z
    change normalShell (incl (param z.1)) (normal (incl (param z.1))) z.2 = _
    rw [hcoord]
    rfl
  have hcomp : IsLocalHomeomorphOn (shell ∘ paramProd) {(basePoint, 0)} := by
    rw [hident]
    exact chartLocal.comp hinto.isLocalHomeomorph.isLocalHomeomorphOn (by rintro _ rfl; rfl)
  have hall := hcomp.of_comp_right hprod.isLocalHomeomorph.isLocalHomeomorphOn
  apply hall (point, 0)
  refine ⟨(basePoint, 0), rfl, ?_⟩
  exact Prod.ext (hi.injective ((hcoord basePoint).trans hbase)) rfl

theorem exists_normal_bicollar {dim : ℕ} {surface : Set (Cartan.Sphere (dim + 1))}
    {normal : Space (dim + 2) → Space (dim + 2)} (hs : ClosedSurface dim surface)
    (hn : UnitNormal dim (inSpace surface) normal) :
    ∃ (shrink : ℝ → ℝ) (collar : surface × ℝ → Cartan.Sphere (dim + 1)),
      shrink 0 = 0 ∧ (∀ height, shrink (-height) = -shrink height) ∧ IsOpenEmbedding collar ∧
      ∀ point height, (collar (point, height)).val =
        normalArc point.val.val (normal point.val.val) (shrink height) := by
  letI : CompactSpace surface := isCompact_iff_compactSpace.mp hs.2.1
  let shell := fun z : surface × ℝ × ℝ => normalShell z.1.val.val (normal z.1.val.val) z.2
  have hinj : Function.Injective (fun point : surface => shell (point, 0)) := by
    intro left right heq
    apply Subtype.ext
    apply Subtype.ext
    simpa [shell, normalShell, normalArc] using heq
  obtain ⟨shrink, hzero, hodd, shrinkInj, hopen⟩ :=
    Cartan.RoundTopology.exists_shrunk_shell_embedding shell hinj (normalShell_local_on_surface hs hn)
  let thick := fun z : surface × ℝ × ℝ => shell (z.1, shrink z.2.1, shrink z.2.2)
  have hunit (point : surface) (angle : ℝ) : ‖normalArc point.val.val (normal point.val.val) angle‖ = 1 := by
    obtain ⟨patch, hp⟩ := hs.2.2 point.val.val ⟨point.val, point.property, rfl⟩
    obtain ⟨hsize, hperp, _⟩ := hn.2 _ _ hp
    apply norm_normalArc (mem_sphere_zero_iff_norm.mp point.val.property) hsize
    rwa [hp.1] at hperp
  let collar : surface × ℝ → Cartan.Sphere (dim + 1) := fun z =>
    ⟨normalArc z.1.val.val (normal z.1.val.val) (shrink z.2), mem_sphere_zero_iff_norm.mpr (hunit _ _)⟩
  let slice := fun z : surface × ℝ => (z.1, z.2, (0 : ℝ))
  have hslice : IsEmbedding slice :=
    (Homeomorph.prodAssoc surface ℝ ℝ).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have hcenter (z : surface × ℝ) : thick (slice z) = (collar z).val := by
    simp [thick, slice, shell, normalShell, hzero, collar]
  have hemb := hopen.isEmbedding.comp hslice
  have hemb' : IsEmbedding collar := IsEmbedding.subtypeVal.of_comp_iff.mp (by
    rw [show Subtype.val ∘ collar = thick ∘ slice from funext fun z => (hcenter z).symm]
    exact hemb)
  have hset : range collar = Subtype.val ⁻¹' range thick := by
    ext point
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨slice z, hcenter z⟩
    · rintro ⟨⟨foot, angle, radius⟩, heq⟩
      have hnorm := (congrArg norm heq).trans (mem_sphere_zero_iff_norm.mp point.property)
      change ‖Real.exp (shrink radius) • normalArc foot.val.val (normal foot.val.val) (shrink angle)‖ = 1 at hnorm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hunit, mul_one, Real.exp_eq_one_iff] at hnorm
      obtain rfl := shrinkInj (hnorm.trans hzero.symm)
      exact ⟨(foot, angle), Subtype.ext ((hcenter (foot, angle)).symm.trans heq)⟩
  refine ⟨shrink, collar, hzero, hodd, ⟨hemb', ?_⟩, fun _ _ => rfl⟩
  rw [hset]
  exact hopen.isOpen_range.preimage continuous_subtype_val

end Cartan.Round
