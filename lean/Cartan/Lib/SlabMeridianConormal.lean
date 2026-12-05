import Cartan.Lib.FoldedFocalMeridianCoordinates
import Cartan.Lib.FocalMeridianConormal
import Cartan.Lib.FocalScalarGraphRegularity

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

namespace Cartan.SlabMeridianConormal

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingContactGerms
  FoldedFocalGateSlopes FoldedFocalMeridianCoordinates FoldedContactFrameCalculus

private theorem wall_pos : (0 : ℝ) < wall := by unfold wall; positivity

private theorem valid_label {label : ℝ} (member : label ∈ Icc 0 wall) : label ∈ labels :=
  ⟨by change -wall ≤ label; linarith [member.1, wall_pos], member.2⟩

private theorem label_near {time label : ℝ} (member : label ∈ Icc 0 wall) (below : label < wall) :
    ∀ᶠ site in 𝓝 (time,label), site.2 ∈ labels := by
  have inside : label ∈ Ioo (-wall) wall := ⟨by linarith [member.1, wall_pos], below⟩
  have near : ∀ᶠ site in 𝓝 (time,label), site.2 ∈ Ioo (-wall) wall :=
    (continuous_snd.continuousAt (x := (time,label))).eventually_mem (isOpen_Ioo.mem_nhds inside)
  exact near.mono fun _ hit => ⟨hit.1.le,hit.2.le⟩

theorem unit_equation_smooth {dim : ℕ} {surface : Set (Sphere (dim+1))} (closed : Round.ClosedSurface dim surface)
    {point : Vec (dim+2)} (member : point ∈ Round.inSpace surface) :
    ∃ equation : Vec (dim+2) → ℝ, ContDiffAt ℝ ∞ equation point ∧
      (∀ᶠ vec in 𝓝 point, vec ∈ Round.inSpace surface → equation vec = 0) ∧
      fderiv ℝ equation point ≠ 0 ∧ fderiv ℝ equation point point = 0 := by
  obtain ⟨patch, valid⟩ := closed.2.2 point member
  obtain ⟨domain, inside, param⟩ := valid.2
  let normal := RoundPatchNormalLine.patchNormal patch.chart patch.base
  have unit : Round.NormalAt patch normal := RoundPatchNormalLine.patchNormal_at
    (fun _ hv => RoundVar.norm_of_mem_inSpace hv) valid
  obtain ⟨equation,smooth,vanish,linear⟩ := EmbeddedPatchGerms.conormal_equation param inside normal unit.2.2
  rw [valid.1] at smooth vanish linear
  refine ⟨equation,smooth.self_of_nhds,eventually_nhdsWithin_iff.mp vanish,?_,?_⟩
  · intro zero
    have pair := linear normal
    rw [zero, zero_apply, real_inner_self_eq_norm_sq, unit.1] at pair
    norm_num at pair
  · rw [linear, ← valid.1]; exact unit.2.1

variable {data : MovingData} {param : ℝ} {rows : BandRows}

private theorem bounded_along (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (gate : ClosedJet param (roundSection data rows) height)
    (time : ℝ) {label : ℝ} (member : label ∈ Icc 0 wall) (velocity : ℝ × ℝ) :
    ∃ bound : ℝ, ∀ᶠ angle in 𝓝[Ioo 0 wall] label,
      |fderiv ℝ (reflectedHeight height) (time,angle) velocity| ≤ bound := by
  let points := sectionSlice (roundSection data rows)
  let radius := Real.exp time
  have radPos : 0 < radius := Real.exp_pos _
  have logEq : Real.log radius = time := Real.log_exp _
  let limit := ‖fderiv ℝ (uncurry points) (time,label)‖ + 1
  have ps := (FoldedEndpointAngularFrame.log_slice tube (fun band => (cap band).1) buffer time (valid_label member)).1
  have approached : Tendsto (fun angle : ℝ => (time,angle)) (𝓝[Ioo 0 wall] label) (𝓝 (time,label)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have near : ∀ᶠ angle in 𝓝[Ioo 0 wall] label, ‖fderiv ℝ (uncurry points) (time,angle)‖ < limit :=
    approached.eventually ((ps.continuousAt_fderiv (by simp)).norm.eventually_lt_const (by dsimp [limit, points]; linarith))
  let control := limit / radius + limit
  let timeBound := (1 / √param + 2 * control) * radius
  refine ⟨|velocity.1| * timeBound + |velocity.2| * control, ?_⟩
  filter_upwards [near, self_mem_nhdsWithin] with angle hBound inside
  have hl := valid_label (Ioo_subset_Icc_self inside)
  have pd := ((FoldedEndpointAngularFrame.log_slice tube (fun band => (cap band).1) buffer time hl).1).differentiableAt (by simp)
  have estimate (index : Fin 2) : ‖derivAxis index points time angle‖ ≤ limit := by
    rw [partial_eq (site := (time,angle)) pd]
    have unit : ‖axisVector index‖ = 1 := by fin_cases index <;> norm_num [axisVector, Prod.norm_def]
    simpa only [unit, mul_one] using ((fderiv ℝ (uncurry points) (time,angle)).le_opNorm (axisVector index)).trans
      (mul_le_mul_of_nonneg_right hBound.le (norm_nonneg _))
  have limPos : 0 ≤ limit := by dsimp [limit]; positivity
  have scale : limit ≤ radius * control := by dsimp [control]; rw [mul_add, mul_div_cancel₀ _ radPos.ne']; linarith [mul_nonneg radPos.le limPos]
  have extra : limit ≤ control := le_add_of_nonneg_left (div_nonneg limPos radPos.le)
  have regular : 0 < ‖derivAxis 1 points time angle‖ := norm_pos_iff.mpr (FoldedEndpointAngularFrame.log_immersed buffer time hl)
  have estimates := FoldedAxialRadiusSlope.partial_bounds (height := height) positive radPos inside gate
    (logEq.symm ▸ (estimate 0).trans scale) (logEq.symm ▸ (estimate 1).trans extra) (logEq.symm ▸ regular)
  rw [logEq, abs_div, abs_of_pos radPos, div_le_iff₀ radPos] at estimates
  have diff := interior_diff smooth time inside
  rw [(open_agreement height inside.2).fderiv_eq]
  let derivation := fderiv ℝ (uncurry height) (time,angle)
  have split : velocity = velocity.1 • axisVector 0 + velocity.2 • axisVector 1 := by ext <;> simp [axisVector]
  calc
    |derivation velocity| = |velocity.1 * derivAxis 0 height time angle + velocity.2 * derivAxis 1 height time angle| := by
      conv_lhs => rw [split, map_add, map_smul, map_smul]
      rw [partial_eq diff, partial_eq diff]; rfl
    _ ≤ _ := (abs_add_le ..).trans (by rw [abs_mul, abs_mul]; gcongr <;> first | exact estimates.1 | exact estimates.2)

private theorem tube_graph (param : ℝ) (height : Field ℝ) (site : ℝ × ℝ) :
    tubeMap data rows param (site,uncurry height site) = FoldedTestPackedPath.meridian data rows param height site := by
  simp only [tubeMap,comp_apply,FoldedTestPackedPath.meridian,logInput,FoldedTestPackedPath.input]

attribute [local irreducible] tubeMap FoldedTestPackedPath.meridian meridianPoint

open FoldedEndpointOrbitTangents FocalMeridianConormal

theorem transverse_equation {size : ℕ} (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force phase map} (solution : Solution (size+1) (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) (time : ℝ) {label : ℝ}
    (member : label ∈ Icc 0 wall) :
    let chart := tubeMap data rows (parameter (size+1))
    let source := ((time,label),height time label)
    let place := meridianPoint (Round.axis (0 : Fin (size+1)))
    ∃ equation : Vec (size+1+6) → ℝ, ContDiffAt ℝ ∞ equation (place (chart source)) ∧
      (∀ᶠ point in 𝓝 (place (chart source)), point ∈ Round.inSpace (range map) → equation point = 0) ∧
      fderiv ℝ (equation ∘ place ∘ chart) source (0,1) ≠ 0 := by
  let param := parameter (size+1)
  let chart := tubeMap data rows param
  let field := reflectedHeight height
  let base := (time,label)
  let graph := fun site => (site,field site)
  let source := graph base
  let vector := Round.axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector,Round.axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let focus := place (chart source)
  let sample := fun angle => chart (graph (time,angle))
  have valid := valid_label member
  have value : field base = height time label := by
    simp [field,base,reflectedHeight,abs_of_nonpos (sub_nonpos.mpr member.2)]
  have small : |field base| ≤ 1/2^18 := value ▸ (gate.1 time label valid).trans (by norm_num)
  have chartS : ContDiffAt ℝ ∞ chart source := tube_smooth positive tube cap buffer source valid
  have fieldC : ContinuousAt field base := by
    rcases member.2.lt_or_eq with below | rfl
    · apply ContinuousAt.congr_of_eventuallyEq _ (open_agreement height (site := (time,label)) below)
      exact (solution.continuousHeight base ⟨trivial,valid⟩).continuousAt
        ((label_near (time := time) member below).mono fun _ hl => ⟨trivial, hl⟩)
    · exact reflected_cont solution.continuousHeight time
  have graphC : ContinuousAt graph base := continuousAt_id.prodMk fieldC
  have chartC : ContinuousAt (chart ∘ graph) base := ContinuousAt.comp (f := graph) (g := chart) chartS.continuousAt graphC
  have ambientC : ContinuousAt (place ∘ chart ∘ graph) base := place.continuous.continuousAt.comp chartC
  have onGraph : ∀ᶠ site in 𝓝 base, place (chart (graph site)) ∈ Round.inSpace (range map) := by
    rcases member.2.lt_or_eq with below | rfl
    · filter_upwards [label_near (time := time) member below, open_agreement height below] with site hl hs
      change meridianPoint vector (tubeMap data rows param (site,reflectedHeight height site)) ∈ _
      rw [hs, tube_graph, ← FoldedOrbitSymmetries.act_identity (meridianPoint vector _)]
      exact contains positive tube cap buffer solution site hl vector unit 1
    · exact reflected_mem positive tube cap buffer solution unit time
  letI : Nonempty (Sphere (size+1+4)) := by obtain ⟨_,⟨src,_⟩,_⟩ := onGraph.self_of_nhds; exact ⟨src⟩
  obtain ⟨ambient,ambientS,ambientZero,nonzero,radial⟩ := unit_equation_smooth
    (RoundVar.closedSurface_of_embedding _ _ map solution.embedding) (point := focus) onGraph.self_of_nhds
  let equation := ambient ∘ place ∘ chart
  let linear := fderiv ℝ ambient focus
  have placedS : ContDiffAt ℝ ∞ (place ∘ chart) source := place.toContinuousLinearMap.contDiff.contDiffAt.comp source chartS
  have smooth : ContDiffAt ℝ 2 equation source := (ambientS.comp source placedS).of_le (by simp)
  have vanish : ∀ᶠ site in 𝓝 base, equation (graph site) = 0 := onGraph.mp (ambientC.tendsto.eventually ambientZero)
  have level : ∀ᶠ site in 𝓝 base, equation (site,field site) = equation source :=
    vanish.mono fun _ hs => hs.trans vanish.self_of_nhds.symm
  let along := 𝓝[Ioo 0 wall] label
  haveI : along.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo wall_pos.ne]; exact member)
  have approach : Tendsto (fun angle : ℝ => (time,angle)) along (𝓝 base) := tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have inside : ∀ᶠ angle in along, angle ∈ Ioo 0 wall := self_mem_nhdsWithin
  have principal : ∀ᶠ angle in along, ContainsOrbit (Round.inSpace (range map)) (sample angle) ∧
      0 < sample angle 2 ∧ ∀ index, 0 < gap (sample angle).ofLp index := by
    filter_upwards [inside] with angle ha
    have hl := valid_label (Ioo_subset_Icc_self ha)
    have sm : |height time angle| ≤ 1 / 2^18 := (gate.1 time angle hl).trans (by norm_num)
    change ContainsOrbit _ (tubeMap _ _ _ ((time,angle),reflectedHeight height _)) ∧ _
    simp only [sample,chart,graph,field, (open_agreement height (site := (time,angle)) ha.2).self_of_nhds, tube_graph]
    exact ⟨contains positive tube cap buffer solution _ hl, (FoldedTestPackedPath.meridian_axis positive height (time,angle)).1,
      fun idx => (FoldedTestPackedPath.meridian_gaps positive buffer height (time,angle) hl sm idx).2 (.inl ha)⟩
  have orbit := orbit_limit (sample := sample) (ambientC.tendsto.comp approach) principal (ambientS.of_le (by simp)) ambientZero
  have normNear : ∀ᶠ point in 𝓝 source, ‖chart point‖ = 1 := by
    rcases member.2.lt_or_eq with below | rfl
    · filter_upwards [(continuous_fst.continuousAt (x := source)).tendsto.eventually (label_near (time := time) member below)] with arg hl
      rw [show chart arg = _ from tube_constant arg.1 arg.2]
      exact FoldedTestPackedPath.meridian_unit positive tube cap buffer _ arg.1 hl
    · exact norm_near positive tube cap buffer time _
  have regular : fderiv ℝ equation source ≠ 0 := by
    intro zero
    apply nonzero
    apply meridian_determines _ orbit.1 orbit.2
    let restricted := linear.comp place.toContinuousLinearMap
    have chartD := chartS.differentiableAt (by simp)
    have derivative : HasFDerivAt equation (restricted.comp (fderiv ℝ chart source)) source :=
      ((ambientS.differentiableAt (by simp)).hasFDerivAt.comp (chart source) place.toContinuousLinearMap.hasFDerivAt).comp source chartD.hasFDerivAt
    apply radial_spans chartD normNear (tube_rank positive tube cap buffer source valid small) restricted radial
    intro dir
    exact congrArg (fun derivation : Input →L[ℝ] ℝ => derivation dir) (derivative.fderiv.symm.trans zero)
  have interior : ∀ᶠ angle in along, DifferentiableAt ℝ field (time,angle) := inside.mono fun angle ha =>
    (interior_diff solution.smoothHeight time ha).congr_of_eventuallyEq (open_agreement height ha.2)
  have transverse := FocalScalarGraphRegularity.vertical_ne_zero approach fieldC smooth regular level interior
    (bounded_along positive tube cap buffer solution.smoothHeight gate time member)
  have eqSource : source = ((time,label), height time label) := Prod.ext rfl value
  refine ⟨ambient, ?_, ?_, ?_⟩ <;> rw [← eqSource]
  · exact ambientS
  · exact ambientZero
  · exact transverse

end Cartan.SlabMeridianConormal
