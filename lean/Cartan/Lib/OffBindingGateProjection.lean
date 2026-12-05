import Cartan.Lib.OuterBufferedRayNeighborhood
import Cartan.Lib.FoldedGateSheetLimits
import Cartan.Proof.folded_doubled_ray_sample_closure

noncomputable section

open Set Filter Topology

namespace Cartan.OffBindingGateProjection

open Folded SharpContinuation FoldedDoubledRayAtlas FoldedCenterPreparation FoldedSheetOrbitLocalization
  OuterBufferedRayProjection OuterBufferedRayNeighborhood FoldedGateSheetLimits FoldedGateImages

set_option maxHeartbeats 1200000

variable {dim : ℕ} {moving : MovingData} {rows : BandRows}
local notation "sectionMap" => roundSection moving rows
local notation "param" => parameter dim

attribute [local irreducible] roundSection FoldedSharpLevelCoordinates.orbitRay meridianOrbit

theorem projected_level (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer sectionMap) {ray : RayMap} (forward : Forward param sectionMap ray)
    (chart : Coordinates ray) {height : Field ℝ} (jet : ClosedJet param sectionMap height)
    {lift : AngularCylinder.Point 5 → ℝ} (values : HeightValues param height lift)
    (continuous : ContinuousOn lift puncturedBase) {point : Sphere (dim + 5)}
    (member : point ∈ graphRange dim sectionMap height) (pos : 0 < pointRadius point) :
    chart.distance (project point) = lift (chart.foot (project point)) := by
  have subset : project '' FoldedLogOrbitPatches.orbits dim (FoldedLogMeridianModel.model param sectionMap height)
      FoldedLogOrbitPatches.signedStrip ⊆ samples param sectionMap height := by
    rintro _ ⟨sample, ⟨⟨logq, label⟩, valid, orbit⟩, rfl⟩
    obtain ⟨rotation, eqn⟩ := projected_sample positive tube buffer height (site := (logq,label)) valid.2 orbit
    exact ⟨logq, label, rotation, valid.2, by rw [eqn]; exact abs_of_pos (BindingLevelPhysicalSamples.strip_positive positive _),
      by rw [eqn]⟩
  rw [FoldedLogOrbitPatches.graph_closure positive tube buffer] at member
  have result := closure_mono subset (mem_closure_image (continuous_projection pos) member)
  rw [← Proof.folded_doubled_ray_sample_closure param positive sectionMap ray forward chart height lift values continuous jet.1] at result
  exact result.2.2

theorem limit_family (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer sectionMap) {ray : RayMap} (forward : Forward param sectionMap ray)
    {force : Vec (dim+6) → ℝ} {states : ℕ → State dim} {limit : State dim}
    (gate : ∀ index, states index ∈ imageGate dim sectionMap force) (conv : Tendsto states atTop (𝓝 limit))
    {point : Sphere (dim+5)} (member : point ∈ (limit.2 : Set _)) (pos : 0 < pointRadius point) :
    project point ∈ innerFamily ray := by
  let carrier : Set (Sphere (dim+5)) := {query | 0 < pointRadius query → project query ∈ innerFamily ray}
  have closed : IsClosed carrier := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro query outside
    change ¬ (0 < pointRadius query → project query ∈ innerFamily ray) at outside
    push Not at outside
    filter_upwards [(isOpen_lt continuous_const (pointRadius_continuous dim)).mem_nhds outside.1,
      (continuous_projection outside.1).preimage_mem_nhds
        ((innerFamily_closed forward).isOpen_compl.mem_nhds outside.2)] with other hp hout
    exact fun hin => hout (hin hp)
  have allStates (index : ℕ) : (states index).2 ∈ {surface : Surface dim | (surface : Set _) ⊆ carrier} := by
    obtain ⟨map, height, solution, jet, eqn⟩ := gate index
    intro other inside radiusPos
    exact projected_base positive tube buffer forward
      (⟨solution.image.symm.trans eqn, solution.continuousHeight, solution.smoothHeight, solution.odd, jet⟩ :
        FoldedShortAngularCover.Presentation dim sectionMap ((states index).2 : Set _) height) inside radiusPos
  have limitInside := (TopologicalSpace.Compacts.isClosed_subsets_of_isClosed closed).mem_of_tendsto
    (continuous_snd.continuousAt.tendsto.comp conv) (Eventually.of_forall allStates)
  exact limitInside member pos

end Cartan.OffBindingGateProjection
