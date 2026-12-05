import Cartan.Lib.OuterBufferedRayProjection
import Cartan.Lib.FoldedDoubledRaySamples

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.OuterBufferedRayNeighborhood

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open AngularCylinder Folded SharpContinuation FoldedCenterPreparation FoldedDoubledRayAtlas
open FoldedLogOrbitPatches FoldedLogMeridianModel FoldedSheetOrbitLocalization OuterBufferedRayProjection

private abbrev InnerBand := ↥(Icc (-(1 / 2 ^ 23 : ℝ)) (1 / 2 ^ 23))

def innerFamily (ray : RayMap) : Set (Point 6) :=
  {point | ∃ branch : Sphere 4 × InnerBand, point.2 = ray (point.1, branch.1.val, branch.2.val)}

theorem innerFamily_closed {param : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}
    (forward : Forward param sectionMap ray) : IsClosed (innerFamily ray) := by
  let relation : Set (Point 6 × (Sphere 4 × InnerBand)) :=
    {pair | pair.1.2 = ray (pair.1.1, pair.2.1.val, pair.2.2.val)}
  have time : Continuous (fun pair : Point 6 × (Sphere 4 × InnerBand) => pair.1.1) := continuous_fst.comp continuous_fst
  have matrix : Continuous (fun pair : Point 6 × (Sphere 4 × InnerBand) => pair.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have amount : Continuous (fun pair : Point 6 × (Sphere 4 × InnerBand) => pair.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have closed : IsClosed relation := isClosed_eq (continuous_snd.comp continuous_fst)
    (forward.smooth.continuousOn.comp_continuous (time.prodMk (matrix.prodMk amount))
      (fun pair => norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp pair.2.1.property).trans_ne one_ne_zero)))
  have projected : Prod.fst '' relation = innerFamily ray := by
    ext point
    constructor
    · rintro ⟨⟨_, branch⟩, eqn, rfl⟩
      exact ⟨branch, eqn⟩
    · rintro ⟨branch, eqn⟩
      exact ⟨(point, branch), eqn, rfl⟩
  rw [← projected]
  exact isClosedMap_fst_of_compactSpace relation closed

theorem innerFamily_subset {ray : RayMap} (chart : Coordinates ray) : innerFamily ray ⊆ chart.tube := by
  rintro ⟨time, angle⟩ ⟨⟨matrix, amount⟩, eqn⟩
  change angle = ray (time, matrix.val, amount.val) at eqn
  rw [eqn]
  exact (FoldedLiftedGraphSamples.unit_reads chart (mem_sphere_zero_iff_norm.mp matrix.property) time amount
    ((abs_le.mpr amount.property).trans_lt (by norm_num))).1

variable {dim : ℕ} {moving : MovingData} {rows : BandRows}
local notation "sectionMap" => roundSection moving rows
local notation "param" => parameter dim

attribute [local irreducible] roundSection FoldedSharpLevelCoordinates.orbitRay model meridianOrbit project

theorem projected_base (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer sectionMap) {ray : RayMap} (forward : Forward param sectionMap ray)
    {base : Set (Sphere (dim + 5))} {height : Field ℝ} (pres : FoldedShortAngularCover.Presentation dim sectionMap base height)
    {point : Sphere (dim + 5)} (member : point ∈ base) (pos : 0 < pointRadius point) :
    project point ∈ innerFamily ray := by
  rw [← pres.image, graph_closure positive tube buffer] at member
  refine closure_minimal ?_ (innerFamily_closed forward) (mem_closure_image (continuous_projection pos) member)
  rintro _ ⟨sample, ⟨⟨logq, label⟩, valid, orbit⟩, rfl⟩
  obtain ⟨rotation, projected⟩ := projected_sample positive tube buffer height (site := (logq, label)) valid.2 orbit
  rw [projected]
  have size := pres.jet.1 logq label valid.2
  let time := stripTime param (Real.exp logq)
  have posTime : 0 < time := BindingLevelPhysicalSamples.strip_positive positive logq
  exact ⟨(⟨sourceDirection rotation label, mem_sphere_zero_iff_norm.mpr (FoldedDoubledRaySamples.source_unit rotation label)⟩,
    ⟨height logq label, abs_le.mp size⟩), (forward.regular logq label valid.2 rotation time (abs_of_pos posTime)
      (height logq label) (size.trans_lt (by norm_num))).symm⟩

def physicalTube {ray : RayMap} (chart : Coordinates ray) (dim : ℕ) : Set (Sphere (dim + 5)) :=
  {point | 0 < pointRadius point ∧ project point ∈ chart.tube}

theorem physicalTube_open {ray : RayMap} (chart : Coordinates ray) (dim : ℕ) : IsOpen (physicalTube chart dim) := by
  apply isOpen_iff_mem_nhds.mpr
  intro point member
  exact inter_mem ((isOpen_lt continuous_const (pointRadius_continuous dim)).mem_nhds member.1)
    ((continuous_projection member.1).preimage_mem_nhds (chart.tube_open.mem_nhds member.2))

theorem uniform_neighborhood (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer sectionMap) {ray : RayMap} (forward : Forward param sectionMap ray) (chart : Coordinates ray)
    {base : Set (Sphere (dim + 5))} {height : Field ℝ} (pres : FoldedShortAngularCover.Presentation dim sectionMap base height)
    (compact : IsCompact base) {cut : ℝ} (cutPos : 0 < cut) :
    ∃ width > (0 : ℝ), ∀ point ∈ Metric.thickening width base, cut < pointRadius point → project point ∈ chart.tube := by
  let hood := {point : Sphere (dim + 5) | pointRadius point < cut} ∪ physicalTube chart dim
  have opened : IsOpen hood := (isOpen_lt (pointRadius_continuous dim) continuous_const).union (physicalTube_open chart dim)
  have encloses : base ⊆ hood := by
    intro point member
    by_cases below : pointRadius point < cut
    · exact Or.inl below
    · have pos := cutPos.trans_le (le_of_not_gt below)
      exact Or.inr ⟨pos, innerFamily_subset chart (projected_base positive tube buffer forward pres member pos)⟩
  obtain ⟨width, widthPos, contained⟩ := compact.exists_thickening_subset_open opened encloses
  exact ⟨width, widthPos, fun point near above => ((contained near).resolve_left above.asymm).2⟩

end Cartan.OuterBufferedRayNeighborhood
