import Cartan.Lib.AxialFaceSolutionOrbit
import Cartan.Lib.FocalMeridianConormal
import Cartan.Lib.FocalScalarGraphRegularity
import Cartan.Spec.folded_axial_focal_reflected_height_jet

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

set_option maxHeartbeats 1300000
set_option maxRecDepth 4400

namespace Cartan.AxialFaceReflectedSolutionJet

open Folded SharpContinuation FoldedCenterPreparation FoldedAxialBarrierContact AxialFocalWeightedEuler
open AxialFaceHeightDerivatives AxialFaceSolutionOrbit FocalMeridianConormal
open AxialFocalWeightedEuler renaming coordinates → faceCoordinates

attribute [local irreducible] AxialFaceSignedTube.chart meridianPoint roundSection

theorem at_site {size : ℕ} {data : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force time map} (solution : Solution (size+1) (roundSection data rows) force time map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) {value : Plane → ℝ}
    (extend : ExtendsHeight height value) {site : Plane} (inside : site ∈ sites) :
    ContDiffAt ℝ 2 (reflected value) (faceCoordinates site) := by
  let chart := AxialFaceSignedTube.chart data rows (parameter (size+1))
  let field := reflected value
  let base := faceCoordinates site
  let graph := fun pos => (pos,field pos)
  let source := graph base
  let vector := Round.axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector,Round.axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let focus := place (chart source)
  let sample := fun step => chart (graph (inward site step))
  have small := (height_bound gate extend inside).trans (by norm_num : (1:ℝ)/2^23 ≤ 1/2^18)
  have chartS : ContDiffAt ℝ 2 chart source := (AxialFaceSignedTube.smooth positive tube cap buffer source (site_input inside)).of_le (by simp)
  have chartD := chartS.differentiableAt (by decide)
  have fieldC := reflected_continuous extend inside
  have graphC : ContinuousAt graph base := continuousAt_id.prodMk fieldC
  have chartC : ContinuousAt (chart ∘ graph) base := ContinuousAt.comp (f := graph) (g := chart) chartS.continuousAt graphC
  have ambientC : ContinuousAt (place ∘ chart ∘ graph) base := place.continuous.continuousAt.comp chartC
  have onGraph : ∀ᶠ point in 𝓝 base, place (chart (graph point)) ∈ Round.inSpace (range map) := by
    filter_upwards [graph_near positive tube cap buffer solution gate extend inside] with pos orbits
    change meridianPoint vector (AxialFaceSignedTube.chart data rows (parameter (size+1)) (pos,reflected value pos)) ∈ _
    simpa only [FoldedOrbitSymmetries.act_identity] using orbits vector unit 1
  letI : Nonempty (Sphere (size+1+4)) := by
    obtain ⟨_,⟨src,_⟩,_⟩ := onGraph.self_of_nhds
    exact ⟨src⟩
  have closed := RoundVar.closedSurface_of_embedding _ _ map solution.embedding
  obtain ⟨ambient,ambientS,ambientZero,nonzero,radial⟩ := unit_equation closed (point := focus) onGraph.self_of_nhds
  let equation := ambient ∘ place ∘ chart
  let linear := fderiv ℝ ambient focus
  have placedS : ContDiffAt ℝ 2 (place ∘ chart) source := place.toContinuousLinearMap.contDiff.contDiffAt.comp source chartS
  have eqS : ContDiffAt ℝ 2 equation source := ambientS.comp source placedS
  have vanish : ∀ᶠ pos in 𝓝 base, equation (graph pos) = 0 := onGraph.mp (ambientC.tendsto.eventually ambientZero)
  have level : ∀ᶠ pos in 𝓝 base, equation (pos,field pos) = equation source := vanish.mono fun _ eqn => eqn.trans vanish.self_of_nhds.symm
  letI : positiveSteps.NeBot := inferInstanceAs (𝓝[>] (0:ℝ)).NeBot
  have limit : Tendsto (fun step => meridianPoint vector (sample step)) positiveSteps (𝓝 focus) := ambientC.tendsto.comp (step_limit site)
  have orbit := orbit_limit (sample := sample) limit ((step_quadrant inside).mono fun _ hp =>
    principal positive tube cap buffer solution gate extend hp) ambientS ambientZero
  have regular : fderiv ℝ equation source ≠ 0 := by
    intro zero
    apply nonzero
    apply meridian_determines _ orbit.1 orbit.2
    let restricted := linear.comp place.toContinuousLinearMap
    have derivative : HasFDerivAt equation (restricted.comp (fderiv ℝ chart source)) source :=
      ((ambientS.differentiableAt (by decide)).hasFDerivAt.comp (chart source) place.toContinuousLinearMap.hasFDerivAt).comp source chartD.hasFDerivAt
    apply radial_spans chartD (unit_near positive tube cap buffer inside (field base))
      (AxialFaceSignedTube.rank positive tube cap buffer source (site_input inside) small) restricted radial
    intro dir
    exact congrArg (fun derivation : AxialFaceSignedTube.Input →L[ℝ] ℝ => derivation dir) (derivative.fderiv.symm.trans zero)
  have differentiable : ∀ᶠ step in positiveSteps, DifferentiableAt ℝ field (inward site step) :=
    (step_quadrant inside).mono fun _ hp => (field_derivative extend solution.smoothHeight hp).1
  apply FocalScalarGraphRegularity.smooth_graph eqS fieldC level
  apply FocalScalarGraphRegularity.vertical_ne_zero (step_limit site) fieldC eqS regular level differentiable
  intro velocity
  obtain ⟨bound,uniform⟩ := directional_bounds positive tube cap buffer solution.smoothHeight gate extend velocity
  exact ⟨bound,(step_quadrant inside).mono fun _ hp => uniform _ hp⟩

theorem reflected_height_jet : Spec.folded_axial_focal_reflected_height_jet := by
  intro moving dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer force time _ map height solution gate value extend site inside
    have positive : 0 < parameter (size+1) := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    exact at_site positive tube cap buffer solution gate extend inside

end Cartan.AxialFaceReflectedSolutionJet
