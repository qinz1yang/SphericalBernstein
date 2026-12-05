import Cartan.Spec.folded_normal_outer_angular_sheet
import Cartan.Lib.FoldedOuterImageEquality
import Cartan.Lib.FoldedOuterSlopeTransfer

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedShortAngularCover FoldedOuterMeridianRoots
  FoldedOuterPhysicalCapture FoldedOuterRayOrbits FoldedOuterImageEquality

attribute [local irreducible] roundSection sectionSlice physicalAngularGraph Round.graph graphRange

private theorem slope_congr {first second : Field ℝ} {logq label : ℝ}
    (same : uncurry first =ᶠ[𝓝 (logq, label)] uncurry second) (param : ℝ) (sectionMap : Field (Vec 4)) :
    slopeSq param sectionMap first logq label = slopeSq param sectionMap second logq label := by
  have lineTime : Tendsto (fun arg : ℝ => (arg, label)) (𝓝 logq) (𝓝 (logq, label)) :=
    (continuous_id.prodMk continuous_const).tendsto logq
  have lineLabel : Tendsto (fun arg : ℝ => (logq, arg)) (𝓝 label) (𝓝 (logq, label)) :=
    (continuous_const.prodMk continuous_id).tendsto label
  have radial := (same.comp_tendsto lineTime).deriv_eq
  have angular := (same.comp_tendsto lineLabel).deriv_eq
  change derivAxis 0 first logq label = derivAxis 0 second logq label at radial
  change derivAxis 1 first logq label = derivAxis 1 second logq label at angular
  simp only [slopeSq, radial, angular]

theorem folded_normal_outer_angular_sheet : Cartan.Spec.folded_normal_outer_angular_sheet := by
  intro moving dim lower param tube rows cap sectionMap buffer base height normal present improved surface cut cutPos
  have positive : 0 < param := by
    have h : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr h)
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  obtain ⟨ray, forward, coords, lift, values, lip, centerS, reads, stable⟩ :=
    compact_roots positive tube cap buffer present surface unit
  let center := lift ∘ site param
  let stop := top param cut
  let box := Icc (0 : ℝ) stop ×ˢ labels
  have hc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨eps, epsPos, slopes⟩ := FoldedOuterSlopeTransfer.tolerance positive tube cap buffer center centerS stop
  let margin : ℝ := 1 / 2^23 - 19 / 10^9
  have marginPos : 0 < margin := by norm_num [margin]
  let tol := min eps margin
  obtain ⟨width, widthPos, widthLt, delta, deltaPos, localRoots⟩ := stable box hc tol (lt_min epsPos marginPos)
  obtain ⟨eta, etaPos, captures⟩ := capture positive tube buffer present surface forward coords values lip cutPos widthPos
  obtain ⟨depth, depthPos, _, ambient, _⟩ := round_normal_graph_tube_and_operator (dim+4) (by omega)
    base normal surface.closed surface.unit
  refine ⟨min delta (min depth eta), lt_min deltaPos (lt_min depthPos etaPos), ?_⟩
  intro offset smooth short image symmetries
  obtain ⟨invar, reflect⟩ := symmetries
  obtain ⟨root, roots⟩ := localRoots offset smooth (short.mono le_rfl (min_le_left ..))
  have captured := captures offset (short.mono le_rfl ((min_le_right ..).trans (min_le_right ..)))
  have shortDepth (foot) (mem : foot ∈ Round.inSpace base) : |offset foot| < depth :=
    (short_jet short mem).1.trans_le ((min_le_right ..).trans (min_le_left ..))
  have closed : IsClosed image := by
    obtain ⟨move, _, represents⟩ := ambient offset (by
      intro foot patch atFoot
      obtain ⟨_, domain, inside, regular⟩ := atFoot
      exact smooth.contDiffAt.comp _ (regular.2.1.contDiffAt (regular.1.mem_nhds inside))) shortDepth
    change IsClosed (Round.graph base normal offset)
    rw [← represents]
    exact (surface.closed.2.1.image move.continuous).isClosed
  let angle : Field ℝ := fun logq label => if Real.exp logq < stop then root (Real.exp logq, label) else 0
  have boxMem (logq label : ℝ) (below : Real.exp logq < stop) (valid : label ∈ labels) :
      (Real.exp logq, label) ∈ box := ⟨⟨(Real.exp_pos _).le, below.le⟩, valid⟩
  have rootSmall (logq label : ℝ) (below : Real.exp logq < stop) (valid : label ∈ labels) :
      |root (Real.exp logq, label)| < 1/2^23 := by
    have near := (roots _ (boxMem logq label below valid)).1
    rw [reads logq label valid] at near
    have gap := widthLt.trans_le (min_le_right eps margin)
    have triangle := abs_add_le (root (Real.exp logq, label) - height logq label) (height logq label)
    rw [sub_add_cancel] at triangle
    dsimp only [margin] at gap
    linarith [improved.1 logq label valid]
  have bounded (logq label : ℝ) (valid : label ∈ labels) : |angle logq label| < 1/2^22 := by
    by_cases inBox : Real.exp logq < stop
    · exact (show angle logq label = root (Real.exp logq, label) by simp [angle, inBox]).symm ▸
        (rootSmall logq label inBox valid).trans (by norm_num)
    · simp [angle, inBox]
  have agrees (rad : ℝ) (bounds : rad ∈ Ioo (0 : ℝ) stop) (label : ℝ) :
      angle (Real.log rad) label = root (rad, label) := by simp [angle, Real.exp_log bounds.1, bounds.2]
  let pull := FoldedOuterSlopeTransfer.pull
  have localEq (logq label : ℝ) (below : Real.exp logq < stop) :
      uncurry angle =ᶠ[𝓝 (logq, label)] uncurry (pull root) := by
    filter_upwards [(Real.continuous_exp.comp continuous_fst).continuousAt.eventually_lt_const below] with pair hb
    exact ite_eq_left hb
  have reg (logq label : ℝ) (below : Real.exp logq < stop) (valid : label ∈ labels) :
      ContDiffAt ℝ ∞ (uncurry angle) (logq, label) := by
    have smoothRoot := (roots _ (boxMem logq label below valid)).2.1
    have here : ContDiffAt ℝ ∞ (uncurry (pull root)) (logq, label) :=
      smoothRoot.comp (f := fun pair : ℝ × ℝ => (Real.exp pair.1, pair.2)) _ (contDiffAt_fst.exp.prodMk contDiffAt_snd)
    exact here.congr_of_eventuallyEq (localEq logq label below)
  have isValid {label : ℝ} (interior : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) : label ∈ labels :=
    ⟨by linarith [interior.1, Real.pi_pos], interior.2.le⟩
  refine ⟨angle, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro point above
    exact image_eq positive tube cap buffer forward coords values lip unit invar closed cutPos bounded
      (fun rad hrad label _ => agrees rad hrad label)
      (fun rad hrad label valid => by
        obtain ⟨near, rootS, _, only⟩ := roots (rad, label) (show (rad, label) ∈ box from ⟨⟨hrad.1, hrad.2.le⟩, valid⟩)
        exact ⟨near, rootS.continuousAt, only⟩) captured point above
  · intro pair member
    exact (reg pair.1 pair.2 (exp_below positive cutPos _ member.1) member.2).continuousAt.continuousWithinAt
  · intro pair member
    exact (reg pair.1 pair.2 (exp_below positive cutPos _ member.1) (isValid member.2)).contDiffWithinAt
  · intro logq label above valid
    have below := exp_below positive cutPos logq above
    have negValid : -label ∈ labels := ⟨by linarith [valid.2], by linarith [valid.1]⟩
    have band := bounded logq label valid
    have negBand : |-angle logq label| < 1/2^22 := by rwa [abs_neg]
    have eqn : angle logq label = root (Real.exp logq, label) := if_pos below
    have eqnNeg : angle logq (-label) = root (Real.exp logq, -label) := if_pos below
    obtain ⟨near, _, _, only⟩ := roots _ (boxMem logq label below valid)
    have hit := (only (angle logq label) (eqn.symm ▸ near.le) band).2 eqn
    have mirrored := reflected_sample positive forward invar reflect axis logq label _ valid band hit
    have closeNeg : |-angle logq label - center (Real.exp logq, -label)| ≤ width := by
      have atNeg : center (Real.exp logq, -label) = -height logq label :=
        (reads logq (-label) negValid).trans (present.odd logq label valid)
      rw [atNeg, neg_sub_neg, abs_sub_comm, eqn]
      rw [reads logq label valid] at near
      exact near.le
    exact eqnNeg.trans (((roots _ (boxMem logq (-label) below negValid)).2.2.2 _ closeNeg negBand).1 mirrored).symm
  · intro logq label above valid
    have below := exp_below positive cutPos logq above
    rw [show angle logq label = root (Real.exp logq, label) from ite_eq_left below]
    exact (rootSmall logq label below valid).le
  · intro logq label above inside
    have below := exp_below positive cutPos logq above
    obtain ⟨_, rootS, jets, _⟩ := roots _ (boxMem logq label below (isValid inside))
    have centerEq : uncurry (pull center) =ᶠ[𝓝 (logq, label)] uncurry height := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds (show (logq, label) ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi/6) from ⟨trivial, inside⟩)]
        with pair member using reads pair.1 pair.2 (isValid member.2)
    rw [slope_congr (localEq logq label below) param sectionMap]
    apply slopes root logq label below.le (isValid inside) (rootS.differentiableAt (by simp))
      (jets.trans_le (min_le_left ..))
    rw [slope_congr centerEq param sectionMap]
    exact improved.2 logq label inside

end Cartan.Proof
