import Cartan.Lib.FoldedLogOrbitPatches
import Cartan.Lib.BindingRadiusDifferential
import Cartan.Lib.CylinderLiftDefining

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.FoldedSheetOrbitLocalization

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingCollar
open FoldedLogMeridianModel FoldedLogOrbitPatches FoldedLogMeridianWeights

variable {dim : ℕ} {moving : MovingData} {rows : BandRows} {param : ℝ}

theorem radius_continuous (positive : 0 < param) : Continuous (radiusAt param) :=
  continuous_iff_continuousAt.mpr fun time => (BindingRadiusDifferential.radial_deriv positive time).continuousAt

def pointRadius (point : Sphere (dim + 5)) := ‖Round.nonaxial dim point.val‖

theorem pointRadius_continuous (dim : ℕ) : Continuous (pointRadius (dim := dim)) :=
  ((Cylinder.nonaxialL dim).continuous.comp continuous_subtype_val).norm

theorem orbit_radius (positive : 0 < param) {sectionMap : Field (Vec 4)} {height : Field ℝ}
    {site : ℝ × ℝ} {point : Sphere (dim + 5)}
    (member : point ∈ meridianOrbit dim (uncurry (model param sectionMap height) site)) :
    pointRadius point = radiusAt param site.1 := by
  have axial := read_orbit positive sectionMap height member
  change ‖Cylinder.axialPart dim point.val‖ = (timeRate param site.1)⁻¹ at axial
  have splitNorm := Cylinder.norm_join_sq' (Cylinder.axialPart dim point.val) (Round.nonaxial dim point.val)
  rw [Cylinder.join_axialPart_nonaxial', mem_sphere_zero_iff_norm.mp point.property, axial, one_pow] at splitNorm
  apply (sq_eq_sq₀ (norm_nonneg _) (BindingRadiusDifferential.radius_pos positive _).le).mp
  linarith only [splitNorm, BindingRadiusDifferential.time_inverse_sq positive site.1]

theorem model_congr_at (param : ℝ) (sectionMap : Field (Vec 4)) {first second : Field ℝ}
    {site : ℝ × ℝ} (agree : uncurry first site = uncurry second site) :
    uncurry (model param sectionMap first) site = uncurry (model param sectionMap second) site :=
  congrArg (fun angle => FoldedLogMeridianModel.insert (radius param site.1 •
    parallelSlice (sectionSlice sectionMap) site.1 site.2 angle, axis param site.1)) agree

theorem graph_congr_on (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows)) {zone : Set ℝ} (opened : IsOpen zone)
    {first second : Field ℝ} (agree : EqOn (uncurry first) (uncurry second)
      ((radiusAt (parameter dim) ⁻¹' zone) ×ˢ labels)) {point : Sphere (dim + 5)}
    (inside : pointRadius point ∈ zone) : point ∈ graphRange dim (roundSection moving rows) first ↔
      point ∈ graphRange dim (roundSection moving rows) second := by
  let samples := fun height => orbits dim (model (parameter dim) (roundSection moving rows) height) signedStrip
  let region := pointRadius (dim := dim) ⁻¹' zone
  have openRegion : IsOpen region := opened.preimage (pointRadius_continuous dim)
  have transfer {left right : Field ℝ} (heights : EqOn (uncurry left) (uncurry right)
      ((radiusAt (parameter dim) ⁻¹' zone) ×ˢ labels)) : point ∈ closure (samples left) → point ∈ closure (samples right) := by
    intro member
    apply closure_mono (s := region ∩ samples left) _ (openRegion.inter_closure ⟨inside, member⟩)
    rintro other ⟨inRegion, site, valid, orbit⟩
    have inZone : radiusAt (parameter dim) site.1 ∈ zone := (orbit_radius positive orbit) ▸ inRegion
    exact ⟨site, valid, model_congr_at _ _ (heights ⟨inZone, valid.2⟩) ▸ orbit⟩
  rw [graph_closure positive tube buffer, graph_closure positive tube buffer]
  exact ⟨transfer agree, transfer agree.symm⟩

theorem actual_orbit (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} {zone : Set ℝ} (opened : IsOpen zone)
    (continuousHeight : ContinuousOn (uncurry height) ((radiusAt (parameter dim) ⁻¹' zone) ×ˢ labels))
    {point : Sphere (dim + 5)} {time : ℝ} (atTime : readAxis point = axis (parameter dim) time)
    (inZone : radiusAt (parameter dim) time ∈ zone)
    (member : point ∈ graphRange dim (roundSection moving rows) height) :
    ∃ site ∈ (radiusAt (parameter dim) ⁻¹' zone) ×ˢ labels,
      point ∈ meridianOrbit dim (uncurry (model (parameter dim) (roundSection moving rows) height) site) := by
  let clock := axis (parameter dim)
  obtain ⟨lower, upper, _, intervalNear, withinZone⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((opened.preimage (radius_continuous positive)).mem_nhds inZone)
  have interiorTime := Icc_mem_nhds_iff.mp intervalNear
  let slab := Icc lower upper ×ˢ labels
  let field := model (parameter dim) (roundSection moving rows) height
  have onSlab : slab ⊆ (radiusAt (parameter dim) ⁻¹' zone) ×ˢ labels := prod_mono withinZone Subset.rfl
  have onStrip : slab ⊆ signedStrip := prod_mono (subset_univ _) Subset.rfl
  let localHeight : C(slab, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp (continuousHeight.mono onSlab)⟩
  obtain ⟨extended, eqHeight⟩ := ContinuousMap.exists_restrict_eq (isClosed_Icc.prod isClosed_Icc) localHeight
  have continuousField : ContinuousOn (uncurry field) slab := by
    apply ((model_continuous positive tube regular buffer (height := curry extended)
      extended.continuous.continuousOn).mono onStrip).congr
    intro site valid
    exact model_congr_at _ _ (congrArg (fun field : C(slab, ℝ) => field ⟨site,valid⟩) eqHeight).symm
  have closed : IsClosed (orbits dim field slab) := (compact_orbits dim (isCompact_Icc.prod isCompact_Icc)
    continuousField (fun site valid => model_unit positive tube regular buffer height site (onStrip valid))).isClosed
  let hood := readAxis (dim := dim) ⁻¹' Ioo (clock lower) (clock upper)
  have monoClock : StrictMono clock := axis_strictMono positive
  have near : point ∈ hood := by
    change readAxis point ∈ Ioo _ _
    rw [atTime]
    exact ⟨monoClock interiorTime.1, monoClock interiorTime.2⟩
  rw [graph_closure positive tube buffer] at member
  have limit := (isOpen_Ioo.preimage (read_continuous dim)).inter_closure
    (t := orbits dim field signedStrip) ⟨near, member⟩
  have clips : hood ∩ orbits dim field signedStrip ⊆ orbits dim field slab := by
    rintro other ⟨inHood, site, valid, orbit⟩
    change readAxis other ∈ Ioo (clock lower) (clock upper) at inHood
    rw [read_orbit positive _ _ orbit] at inHood
    exact ⟨site, ⟨⟨(monoClock.lt_iff_lt.mp inHood.1).le, (monoClock.lt_iff_lt.mp inHood.2).le⟩, valid.2⟩, orbit⟩
  obtain ⟨site, valid, orbit⟩ := closure_minimal clips closed limit
  exact ⟨site, onSlab valid, orbit⟩

end Cartan.FoldedSheetOrbitLocalization
