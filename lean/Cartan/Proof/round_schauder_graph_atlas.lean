import Cartan.Spec.round_schauder_graph_atlas
import Cartan.Lib.BindingChartProjectedPatch
import Cartan.Lib.RoundPatchTangentCoordinates

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Cartan.Proof

private theorem centered_affine_ball {dim amb : ℕ} {carrier : Set (Vec amb)}
    {point : Vec amb} {patch : Round.Patch dim amb} (here : patch.At carrier point) :
    ∃ (chart : Vec dim → Vec amb) (project : Vec amb →L[ℝ] Vec dim),
      Round.ParametrizesOn carrier chart (ball 0 3) ∧ chart 0 = point ∧
      ∀ coord ∈ ball 0 3, project (chart coord - point) = coord := by
  let read := PatchCoordinates.tangentReader patch
  have ident : read.comp (fderiv ℝ patch.chart patch.base) = ContinuousLinearMap.id ℝ (Vec dim) := by
    ext1 vector
    exact PatchCoordinates.reader_leftInverse here vector
  have rank : Function.Bijective (read.comp (fderiv ℝ patch.chart patch.base)) := by
    rw [ident]
    exact Function.bijective_id
  obtain ⟨lift, atCenter, sectionData, recover⟩ :=
    BindingChartProjectedPatch.projected_section here read rank
  obtain ⟨region, regionSub, openRegion, centerMem⟩ := _root_.mem_nhds_iff.mp recover
  have continuousLift := sectionData.self_of_nhds.1.continuousAt
  have nearRegion : ∀ᶠ site in 𝓝 (read point), lift site ∈ region :=
    continuousLift.eventually (openRegion.mem_nhds (atCenter.symm ▸ centerMem))
  obtain ⟨radius, radiusPos, ballData⟩ := Metric.mem_nhds_iff.mp (sectionData.and nearRegion)
  let scale := radius / 3
  have scalePos : 0 < scale := by dsimp [scale]; positivity
  let shift := fun coord : Vec dim => read point + scale • coord
  let chart := lift ∘ shift
  let project := scale⁻¹ • read
  let reader := fun value : Vec amb => project (value - point)
  have readerCont : Continuous reader := project.continuous.comp (continuous_id.sub continuous_const)
  have shiftSmooth : ContDiff ℝ ∞ shift := by dsimp [shift]; fun_prop
  have shiftMem {coord : Vec dim} (inside : coord ∈ ball 0 3) : shift coord ∈ ball (read point) radius := by
    rw [mem_ball_zero_iff] at inside
    rw [mem_ball, dist_eq_norm]
    calc
      ‖shift coord - read point‖ = scale * ‖coord‖ := by simp [shift, norm_smul, abs_of_pos scalePos]
      _ < scale * 3 := mul_lt_mul_of_pos_left inside scalePos
      _ = radius := by dsimp [scale]; ring
  have smooth : ContDiffOn ℝ ∞ chart (ball 0 3) := fun coord hc =>
    (((ballData (shiftMem hc)).1.1).comp coord shiftSmooth.contDiffAt).contDiffWithinAt
  have left (coord) (hc : coord ∈ ball 0 3) : reader (chart coord) = coord := by
    change scale⁻¹ • read (lift (shift coord) - point) = coord
    rw [map_sub, (ballData (shiftMem hc)).1.2.2]
    simp [shift, inv_smul_smul₀ scalePos.ne']
  refine ⟨chart, project, ⟨isOpen_ball, smooth, ?_, ?_, ?_⟩, ?_, left⟩
  · intro coord hc
    have chartDiff := (smooth.contDiffAt (isOpen_ball.mem_nhds hc)).differentiableAt (by simp)
    have deriv := project.hasFDerivAt.comp coord (chartDiff.hasFDerivAt.sub_const point)
    have agree : (fun site => project (chart site - point)) =ᶠ[𝓝 coord] id := by
      filter_upwards [isOpen_ball.mem_nhds hc] with site hs using left site hs
    have eqn := (deriv.congr_of_eventuallyEq agree.symm).unique (hasFDerivAt_id coord)
    have inv : Function.LeftInverse project (fderiv ℝ chart coord) :=
      fun vector => DFunLike.congr_fun eqn vector
    exact inv.injective
  · apply Topology.IsEmbedding.of_comp (continuousOn_iff_continuous_domRestrict.mp smooth.continuousOn) readerCont
    have eqn : reader ∘ (ball (0 : Vec dim) 3).domRestrict chart = Subtype.val :=
      funext fun coord => left coord coord.property
    rw [eqn]
    exact Topology.IsEmbedding.subtypeVal
  · refine ⟨region ∩ reader ⁻¹' ball 0 3, openRegion.inter (isOpen_ball.preimage readerCont), ?_⟩
    ext value
    constructor
    · rintro ⟨coord, hc, rfl⟩
      have facts := ballData (shiftMem hc)
      refine ⟨facts.1.2.1, facts.2, ?_⟩
      change reader (chart coord) ∈ ball 0 3
      rwa [left coord hc]
    · rintro ⟨onCarrier, inRegion, coordMem⟩
      refine ⟨reader value, coordMem, ?_⟩
      have shiftEq : shift (reader value) = read value := by
        change read point + scale • (scale⁻¹ • read (value - point)) = read value
        rw [smul_inv_smul₀ scalePos.ne', map_sub]
        abel
      change lift (shift (reader value)) = value
      rw [shiftEq]
      exact regionSub inRegion onCarrier
  · simpa [chart, shift] using atCenter

theorem round_schauder_graph_atlas : Cartan.Spec.round_schauder_graph_atlas := by
  classical
  intro dim surface closed
  let carrier := Round.inSpace surface
  have compact : IsCompact carrier := closed.2.1.image continuous_subtype_val
  have localChart (point : carrier) :
      ∃ (chart : Vec (dim + 4) → Vec (dim + 6)) (project : Vec (dim + 6) →L[ℝ] Vec (dim + 4)),
        Round.ParametrizesOn carrier chart (ball 0 3) ∧ chart 0 = point.val ∧
        ∀ coord ∈ ball 0 3, project (chart coord - point.val) = coord := by
    obtain ⟨patch, here⟩ := closed.2.2 point.val point.property
    exact centered_affine_ball here
  choose chart project param atZero left using localChart
  let inner (point : carrier) := chart point '' ball 0 1
  have innerNear (point : carrier) : inner point ∈ 𝓝[carrier] point.val := by
    have near := EmbeddedPatchGerms.chart_image_mem (param point) (mem_ball_self (by norm_num))
      (Metric.ball_mem_nhds (0 : Vec (dim + 4)) (by norm_num : (0 : ℝ) < 1))
    rwa [atZero] at near
  obtain ⟨selected, cover⟩ := compact.elim_nhdsWithin_subcover'
    (fun point hp => inner ⟨point, hp⟩) (fun point hp => innerNear ⟨point, hp⟩)
  let labels := Fintype.equivFin selected
  let center (index : Fin (Fintype.card selected)) : carrier := (labels.symm index).val
  refine ⟨{ count := Fintype.card selected, chart := fun index => chart (center index),
            param := fun index => param (center index), origin := fun index => (center index).val,
            project := fun index => project (center index), leftInverse := fun index => left (center index),
            cover := ?_ }⟩
  intro point hp
  obtain ⟨site, coverSite⟩ := mem_iUnion.mp (cover hp)
  obtain ⟨member, inside⟩ := mem_iUnion.mp coverSite
  refine ⟨labels ⟨site, member⟩, ?_⟩
  simpa only [center, Equiv.symm_apply_apply] using inside

end Cartan.Proof
