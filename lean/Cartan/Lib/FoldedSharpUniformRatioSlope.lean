import Cartan.Lib.FoldedSharpJacobianField
import Cartan.Lib.FoldedSharpMeridianBlockRank
import Cartan.Spec.folded_volume_ratio_compact_derivative
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedSharpUniformRatioSlope

open Folded FoldedCenterPreparation FoldedInvariantTubeJetMetric FoldedFrozenTubeSamples
open FoldedFrozenTubeLocalChart FoldedSixJetRowChart FoldedSharpJacobianField
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

private def admissible (data : MovingData) (dim : ℕ) (change : Parameter) (pos : Triple) : Prop :=
  SectionBuffer (Section data dim change) ∧ regular pos

private theorem local_bound {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) {pos : Triple} (label : pos 1 ∈ Icc (0 : ℝ) wall)
    (small : |pos 2| ≤ 1 / 2 ^ 22) : ∃ bound : ℝ, ∀ᶠ arg : Joint in 𝓝 (0, pos),
      admissible data dim arg.1 arg.2 → slope (parameter dim) (Section data dim arg.1) arg.2 ≤ bound := by
  let param := parameter dim
  let origin : Joint := (0, pos)
  obtain ⟨ray, value, rayReg, valueReg, agree⟩ := FoldedSharpJacobianField.chart tube label
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  have zeroBuffer : SectionBuffer (Section data dim 0) := FoldedFrozenTubeGradient.section_zero data dim ▸
    FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have incl : ContinuousAt (fun site : Triple => ((0 : Parameter), site)) pos :=
    continuousAt_const.prodMk continuousAt_id
  have frozenRay : (fun site => ray (0, site)) =ᶠ[𝓝 pos] rayAt (Section data dim 0) := by
    filter_upwards [incl.tendsto agree] with site eqn using (eqn zeroBuffer).1
  let rate := fun arg : Joint => timeRate param (arg.2 0)
  let block := fun arg : Joint => gramBlock (rate arg) (velocity ray arg)
  have rateNe : rate origin ≠ 0 := by dsimp [rate, timeRate]; positivity
  have detNe : (block origin).det ≠ 0 :=
    (gram_positive rateNe (FoldedSharpMeridianBlockRank.independent tube label (small.trans (by norm_num)) rayReg frozenRay)).det_pos.ne'
  have rateCont : ContinuousAt rate origin := by
    have tc : Continuous (fun arg : Joint => arg.2 0) := (continuous_apply (0 : Fin 3)).comp continuous_snd
    have ec : ContinuousAt (fun arg : Joint => Real.exp (2 * arg.2 0)) origin :=
      (Real.continuous_exp.comp (continuous_const.mul tc)).continuousAt
    unfold rate timeRate
    exact (continuousAt_const.add (continuousAt_const.div ec (Real.exp_pos _).ne')).sqrt
  have blockCont : ContinuousAt block origin := by
    apply continuousAt_pi.mpr; intro row
    apply continuousAt_pi.mpr; intro col
    change ContinuousAt (fun arg => ⟪velocity ray arg row, velocity ray arg col⟫_ℝ +
      if row = 0 ∧ col = 0 then (rate arg)⁻¹ ^ 2 else 0) origin
    apply ((velocity_cont rayReg row).inner (velocity_cont rayReg col)).add
    split_ifs
    · exact (rateCont.inv₀ rateNe).pow 2
    · exact continuousAt_const
  have detCont : ContinuousAt (fun arg => (block arg).det) origin :=
    continuous_id.matrix_det.continuousAt.comp (f := block) blockCont
  have invCont : ContinuousAt (fun arg => (block arg)⁻¹) origin :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ detNe)).comp (f := block) blockCont
  let length := fun arg : Joint => √(quadratic (block arg)⁻¹ (velocity value arg))
  have lengthCont : ContinuousAt length origin := by
    have cont : Continuous (fun pair : SqMat 3 × Triple => quadratic pair.1 pair.2) := by
      unfold quadratic Matrix.mulVec dotProduct
      fun_prop
    exact (cont.continuousAt.comp (f := fun arg => ((block arg)⁻¹, velocity value arg))
      (invCont.prodMk (continuousAt_pi.mpr (velocity_cont valueReg)))).sqrt
  refine ⟨length origin + 1, ?_⟩
  filter_upwards [lengthCont.eventually_lt_const (lt_add_one _), eventually_eventually_nhds.mpr agree,
    rayReg.eventually (by decide), valueReg.eventually (by decide), detCont.eventually_ne detNe]
    with arg lengthBound near smoothRay smoothValue nonsing allowed
  obtain ⟨buffer, inside⟩ := allowed
  have incl : ContinuousAt (fun site : Triple => (arg.1, site)) arg.2 := continuousAt_const.prodMk continuousAt_id
  have rayEq : (fun site => ray (arg.1, site)) =ᶠ[𝓝 arg.2] rayAt (Section data dim arg.1) := by
    filter_upwards [incl.tendsto near] with site eqn using (eqn buffer).1
  have valueEq : (fun site => value (arg.1, site)) =ᶠ[𝓝 arg.2] jacobian param (Section data dim arg.1) := by
    filter_upwards [incl.tendsto near, (continuous_apply (1 : Fin 3)).continuousAt.eventually_mem
      (Ioo_mem_nhds inside.1 inside.2)] with site eqn member using (eqn buffer).2 member
  have action := block_action param (active_column (smoothRay.differentiableAt (by decide)) rayEq)
  have covector := invariant_covector (smoothValue.differentiableAt (by decide)) valueEq
  unfold FoldedSharpJacobianField.slope FoldedTubeVolumeJets.jetLength
  rw [covector]
  exact (gradient_le action (isUnit_iff_ne_zero.mpr nonsing) _).trans lengthBound.le

private theorem bounded_on_compact {Base Site : Type*} [TopologicalSpace Base] [TopologicalSpace Site]
    {domain : Set Site} (compact : IsCompact domain) {base : Base}
    (allowed : Base → Site → Prop) (value : Base → Site → ℝ)
    (localBounds : ∀ site ∈ domain, ∃ bound : ℝ, ∀ᶠ arg : Base × Site in 𝓝 (base, site),
      allowed arg.1 arg.2 → value arg.1 arg.2 ≤ bound) :
    ∃ bound : ℝ, ∀ᶠ change in 𝓝 base, ∀ site ∈ domain, allowed change site → value change site ≤ bound := by
  apply compact.induction_on (p := fun subset => ∃ bound : ℝ, ∀ᶠ change in 𝓝 base,
    ∀ site ∈ subset, allowed change site → value change site ≤ bound)
  · exact ⟨0, Eventually.of_forall (by simp)⟩
  · rintro smaller larger subset ⟨bound, near⟩
    exact ⟨bound, near.mono fun _ estimate site member => estimate site (subset member)⟩
  · rintro first second ⟨left, leftGood⟩ ⟨right, rightGood⟩
    refine ⟨max left right, ?_⟩
    filter_upwards [leftGood, rightGood] with change goodLeft goodRight site member valid
    rcases member with inside | inside
    · exact (goodLeft site inside valid).trans (le_max_left ..)
    · exact (goodRight site inside valid).trans (le_max_right ..)
  · intro site member
    obtain ⟨bound, near⟩ := localBounds site member
    rw [nhds_prod_eq] at near
    obtain ⟨region, neighborhood, estimate⟩ := Filter.mem_prod_iff_right.mp near
    exact ⟨region, mem_nhdsWithin_of_mem_nhds neighborhood, bound, estimate⟩

theorem compact_derivative : Spec.folded_volume_ratio_compact_derivative := by
  intro moving dim dimension param tube left right
  let intervals : Fin 3 → Set ℝ := ![Icc left right, Icc (0 : ℝ) wall, Icc (-(1 / 2 ^ 22 : ℝ)) (1 / 2 ^ 22)]
  let window : Set Triple := univ.pi intervals
  have compact : IsCompact window := isCompact_univ_pi (fun index => by fin_cases index <;> exact isCompact_Icc)
  obtain ⟨bound, uniform⟩ := bounded_on_compact compact (admissible moving dim)
    (fun change => slope param (Section moving dim change))
    (fun site inside => local_bound dimension tube (inside 1 (mem_univ _)) (abs_le.mpr (inside 2 (mem_univ _))))
  obtain ⟨radius, radiusPos, ball⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨geomCut, geomPos, stable⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim dimension tube
  let cutoff := min geomCut (radius / 2)
  have cutPos : 0 < cutoff := lt_min geomPos (half_pos radiusPos)
  refine ⟨max 0 bound, le_max_left .., cutoff, cutPos, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have buffer := stable rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  obtain ⟨change, amount, represents⟩ := FoldedSixJetRowChart.represents_rows cutPos caps close
  have sectionEq : Section moving dim change = roundSection moving rows := by
    funext beta label
    apply SquareRoundSpatialModel.round_congr
    exact fun band => represents band _ (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem beta))
  have near : dist change 0 < radius := by
    rw [dist_zero_right]
    exact amount.trans_lt ((min_le_right ..).trans_lt (half_lt_self radiusPos))
  intro time onTime label angle regularLabel narrowAngle
  let site : Triple := ![time, label, angle]
  have member : site ∈ window := by
    intro index _
    fin_cases index
    · exact onTime
    · exact Ioo_subset_Icc_self regularLabel
    · exact abs_le.mp narrowAngle.le
  have result := ball (y := change) near site member ⟨sectionEq.symm ▸ buffer, regularLabel⟩
  rw [sectionEq] at result
  exact result.trans (le_max_right ..)

end Cartan.FoldedSharpUniformRatioSlope
