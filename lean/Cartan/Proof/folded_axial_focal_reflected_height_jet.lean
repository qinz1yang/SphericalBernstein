import Cartan.Spec.folded_axial_focal_reflected_height_jet
import Cartan.Lib.AxialFocalClosedGraphSamples
import Cartan.Lib.FocalMeridianConormal
import Cartan.Lib.FocalScalarGraphRegularity

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedAxialBarrierContact AxialFocalWeightedEuler
open AxialFocalCollarGerms AxialFocalClosedGraphSamples FoldedEndpointOrbitTangents FocalMeridianConormal

attribute [local irreducible] AxialFocalSignedTubeChart.tubeChart

private theorem axial_focal_height_at {size : ℕ} {moving : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube moving (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows moving (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection moving rows))
    {height force time map} (solution : Solution (size+1) (roundSection moving rows) force time map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection moving rows) height) {value : Plane → ℝ}
    (extend : ExtendsHeight height value) {site : Plane} (member : site ∈ sites) :
    ContDiffAt ℝ 2 (reflected value) (AxialFocalWeightedEuler.coordinates site) := by
  let chart := AxialFocalSignedTubeChart.tubeChart moving rows (parameter (size+1))
  let field := reflected value
  let base := AxialFocalWeightedEuler.coordinates site
  let graph := fun point => (point, field point)
  let source := graph base
  let vector := Round.axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector, Round.axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let focus := place (chart source)
  let sample := fun step => chart (graph (inward site step))
  have small : |field base| ≤ 1 / 2 ^ 18 := (height_bound gate extend member).trans (by norm_num)
  have chartS : ContDiffAt ℝ 2 chart source :=
    (AxialFocalSignedTubeChart.chart_smooth positive tube cap buffer source (site_label member)).of_le (by simp)
  have chartD := chartS.differentiableAt (by decide)
  have fieldC : ContinuousAt field base := field_cont extend (coordinates_window member)
  have graphC : ContinuousAt graph base := continuousAt_id.prodMk fieldC
  have chartC : ContinuousAt (chart ∘ graph) base := ContinuousAt.comp (f := graph) (g := chart) chartS.continuousAt graphC
  have ambientC : ContinuousAt (place ∘ chart ∘ graph) base :=
    ContinuousAt.comp (f := chart ∘ graph) (g := place) place.continuous.continuousAt chartC
  have onGraph : ∀ᶠ point in 𝓝 base, place (chart (graph point)) ∈ Round.inSpace (range map) := by
    filter_upwards [window_open.mem_nhds (coordinates_window member)] with point inside
    have onOrbit := graph_orbits positive tube cap buffer solution gate extend inside vector unit 1
    rw [FoldedOrbitSymmetries.act_identity] at onOrbit
    exact onOrbit
  let : Nonempty (Sphere (size+1+4)) := by
    obtain ⟨_, ⟨src,_⟩,_⟩ := onGraph.self_of_nhds
    exact ⟨src⟩
  have closed := RoundVar.closedSurface_of_embedding _ _ map solution.embedding
  obtain ⟨ambient, ambientS, ambientZero, nonzero, radial⟩ := unit_equation closed (point := focus) onGraph.self_of_nhds
  let equation := ambient ∘ place ∘ chart
  let linear := fderiv ℝ ambient focus
  have placedS : ContDiffAt ℝ 2 (place ∘ chart) source := place.toContinuousLinearMap.contDiff.contDiffAt.comp source chartS
  have smooth : ContDiffAt ℝ 2 equation source := ambientS.comp source placedS
  have vanish : ∀ᶠ point in 𝓝 base, equation (graph point) = 0 := onGraph.mp (ambientC.tendsto.eventually ambientZero)
  have level : ∀ᶠ point in 𝓝 base, equation (point,field point) = equation source :=
    vanish.mono fun _ eqn => eqn.trans vanish.self_of_nhds.symm
  have limit : Tendsto (fun step => meridianPoint vector (sample step)) positiveSteps (𝓝 focus) :=
    ambientC.tendsto.comp (approach site)
  have orbit := orbit_limit (sample := sample) limit ((inward_quadrant member).mono fun _ inside =>
    principal_graph positive tube cap buffer solution gate extend inside) ambientS ambientZero
  have regular : fderiv ℝ equation source ≠ 0 := by
    intro zero
    apply nonzero
    apply meridian_determines _ orbit.1 orbit.2
    let restricted := linear.comp place.toContinuousLinearMap
    have derivative : HasFDerivAt equation (restricted.comp (fderiv ℝ chart source)) source :=
      ((ambientS.differentiableAt (by decide)).hasFDerivAt.comp (chart source) place.toContinuousLinearMap.hasFDerivAt).comp
        source chartD.hasFDerivAt
    apply radial_spans chartD (norm_near_site positive tube cap buffer member (field base))
      (AxialFocalSignedTubeChart.chart_rank positive tube cap buffer source (site_label member) small) restricted radial
    exact fun dir => congrArg (fun derivation : (Plane × ℝ) →L[ℝ] ℝ => derivation dir) (derivative.fderiv.symm.trans zero)
  obtain ⟨differentiable, bounded⟩ := inward_derivatives positive tube cap buffer extend solution.smoothHeight gate member
  exact FocalScalarGraphRegularity.smooth_graph smooth fieldC level
    (FocalScalarGraphRegularity.vertical_ne_zero (approach site) fieldC smooth regular level differentiable bounded)

theorem folded_axial_focal_reflected_height_jet : Cartan.Spec.folded_axial_focal_reflected_height_jet := by
  intro moving dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer force time _ map height solution gate value extend site member
    have positive : 0 < parameter (size+1) :=
      div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    exact axial_focal_height_at positive tube cap buffer solution gate extend member

end Cartan.Proof
