import Cartan.Spec.folded_binding_reflected_height_c2
import Cartan.Lib.FoldedFocalMeridianCoordinates
import Cartan.Lib.FocalMeridianConormal
import Cartan.Lib.FocalScalarGraphRegularity

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

set_option maxHeartbeats 1300000
set_option maxRecDepth 4200

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingContactGerms FoldedFocalGateSlopes
open FoldedFocalMeridianCoordinates FoldedEndpointOrbitTangents FocalMeridianConormal

private theorem tube_graph (data : MovingData) (rows : BandRows) (param : ℝ) (height : Field ℝ) (site : ℝ × ℝ) :
    tubeMap data rows param (site,uncurry height site) = FoldedTestPackedPath.meridian data rows param height site := by
  simp only [tubeMap,comp_apply,FoldedTestPackedPath.meridian,logInput,FoldedTestPackedPath.input]

attribute [local irreducible] tubeMap FoldedTestPackedPath.meridian meridianPoint

private theorem principal_samples {size : ℕ} {data : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force time map} (solution : Solution (size+1) (roundSection data rows) force time map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) (rad : ℝ) :
    ∀ᶠ label in 𝓝[<] wall,
      let point := tubeMap data rows (parameter (size+1)) ((rad,label),reflectedHeight height (rad,label))
      ContainsOrbit (Round.inSpace (range map)) point ∧ 0 < point 2 ∧ ∀ idx, 0 < gap point.ofLp idx := by
  apply interior_near.mono
  intro label inside
  have valid : label ∈ labels := ⟨by linarith [inside.1,Real.pi_pos],inside.2.le⟩
  have small : |height rad label| ≤ 1 / 2^18 := (gate.1 rad label valid).trans (by norm_num)
  have along := (open_agreement height (site := (rad,label)) inside.2).self_of_nhds
  dsimp only
  rw [along,tube_graph]
  exact ⟨contains positive tube cap buffer solution (rad,label) valid,
    (FoldedTestPackedPath.meridian_axis positive height (rad,label)).1,
    fun idx => (FoldedTestPackedPath.meridian_gaps positive buffer height (rad,label) valid small idx).2 (.inl inside)⟩

private theorem finite_wall {size : ℕ} {data : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force time map} (solution : Solution (size+1) (roundSection data rows) force time map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) (rad : ℝ) :
    ContDiffAt ℝ 2 (reflectedHeight height) (rad,wall) := by
  let param := parameter (size+1)
  let chart := tubeMap data rows param
  let field := reflectedHeight height
  let base := (rad,wall)
  let graph := fun site => (site,field site)
  let source := graph base
  let vector := Round.axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector,Round.axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let focus := place (chart source)
  let sample := fun label => chart (graph (rad,label))
  have valid : wall ∈ labels := ⟨by dsimp [wall]; linarith [Real.pi_pos],le_rfl⟩
  have small : |field base| ≤ 1 / 2^18 := by
    have eq : field base = height rad wall := by simp [field,base,reflectedHeight]
    rw [eq]; exact (gate.1 rad wall valid).trans (by norm_num)
  have chartS : ContDiffAt ℝ 2 chart source := (tube_smooth positive tube cap buffer source valid).of_le (by simp)
  have chartD := chartS.differentiableAt (by decide)
  have graphC : ContinuousAt graph base := continuousAt_id.prodMk (reflected_cont solution.continuousHeight rad)
  have chartC : ContinuousAt (chart ∘ graph) base := ContinuousAt.comp (f := graph) (g := chart) chartS.continuousAt graphC
  have ambientC : ContinuousAt (place ∘ chart ∘ graph) base :=
    ContinuousAt.comp (f := chart ∘ graph) (g := place) place.continuous.continuousAt chartC
  have onGraph : ∀ᶠ site in 𝓝 base, place (chart (graph site)) ∈ Round.inSpace (range map) :=
    reflected_mem positive tube cap buffer solution (axis := vector) unit rad
  letI : Nonempty (Sphere (size+1+4)) := by
    obtain ⟨_,⟨src,_⟩,_⟩ := onGraph.self_of_nhds
    exact ⟨src⟩
  have closed := RoundVar.closedSurface_of_embedding _ _ map solution.embedding
  obtain ⟨ambient,ambientS,ambientZero,nonzero,radial⟩ := unit_equation closed (point := focus) onGraph.self_of_nhds
  let equation := ambient ∘ place ∘ chart
  let linear := fderiv ℝ ambient focus
  have placedS : ContDiffAt ℝ 2 (place ∘ chart) source := place.toContinuousLinearMap.contDiff.contDiffAt.comp source chartS
  have smooth : ContDiffAt ℝ 2 equation source := ambientS.comp source placedS
  have vanish : ∀ᶠ site in 𝓝 base, equation (graph site) = 0 :=
    onGraph.mp (ambientC.tendsto.eventually ambientZero)
  have level : ∀ᶠ site in 𝓝 base, equation (site,field site) = equation source :=
    vanish.mono fun _ hs => hs.trans vanish.self_of_nhds.symm
  have limit : Tendsto (fun label => meridianPoint vector (sample label)) (𝓝[<] wall) (𝓝 focus) :=
    ambientC.tendsto.comp (approach rad)
  have orbit := orbit_limit (sample := sample) limit (principal_samples positive tube cap buffer solution gate rad) ambientS ambientZero
  have regular : fderiv ℝ equation source ≠ 0 := by
    intro zero
    apply nonzero
    apply meridian_determines _ orbit.1 orbit.2
    let restricted := linear.comp place.toContinuousLinearMap
    have derivative : HasFDerivAt equation (restricted.comp (fderiv ℝ chart source)) source :=
      ((ambientS.differentiableAt (by decide)).hasFDerivAt.comp (chart source) place.toContinuousLinearMap.hasFDerivAt).comp source chartD.hasFDerivAt
    apply radial_spans chartD (norm_near positive tube cap buffer rad (field base))
      (tube_rank positive tube cap buffer source valid small) restricted radial
    intro dir
    exact congrArg (fun derivation : Input →L[ℝ] ℝ => derivation dir) (derivative.fderiv.symm.trans zero)
  have interior : ∀ᶠ label in 𝓝[<] wall, DifferentiableAt ℝ field (rad,label) := by
    apply interior_near.mono
    intro label inside
    exact (interior_diff solution.smoothHeight rad inside).congr_of_eventuallyEq (open_agreement height inside.2)
  have fieldC := reflected_cont solution.continuousHeight rad
  exact FocalScalarGraphRegularity.smooth_graph smooth fieldC level
    (FocalScalarGraphRegularity.vertical_ne_zero (approach rad) fieldC smooth regular level interior
      (bounded positive tube cap buffer solution.smoothHeight gate rad))

theorem folded_binding_reflected_height_c2 : Cartan.Spec.folded_binding_reflected_height_c2 := by
  intro data dim rows force large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube cap buffer time _ map height solution gate rad _
    have positive : 0 < parameter (size+1) :=
      div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    exact finite_wall positive tube cap buffer solution gate rad

end Cartan.Proof
