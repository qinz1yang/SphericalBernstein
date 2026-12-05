import Cartan.Spec.folded_sharp_center_row_jet_stability
import Cartan.Lib.FoldedCenterRowSlopeChart

noncomputable section

open Set Filter Topology

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedInvariantTubeJetMetric FoldedFrozenTubeSamples
open FoldedFrozenTubeLocalChart FoldedFrozenTubeGradient FoldedCenterRowProfileChart FoldedCenterRowSlopeChart
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter)

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

private def closeReadings (data : MovingData) (dim : ℕ) (loss : ℝ) (change : Parameter) (pos : Triple) :=
  SectionBuffer (Section data dim change) → regular pos → narrow pos →
    |valueAtPos dim (Section data dim change) pos| ≤ |valueAtPos dim (Section data dim 0) pos| + loss ∧
    slopeAtPos dim (Section data dim change) pos ≤ slopeAtPos dim (Section data dim 0) pos + loss

private theorem close_near {data : MovingData} {dim : ℕ} (hp : 0 < parameter dim)
    (tube : BufferedTube data (parameter dim)) {loss : ℝ} (positive : 0 < loss) {pos : Triple}
    (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1/2^22) :
    ∀ᶠ arg : Joint in 𝓝 (0,pos), closeReadings data dim loss arg.1 arg.2 := by
  obtain ⟨value,length,vc,lc,agree⟩ := readings_chart hp tube label small
  let origin : Joint := (0,pos)
  let freeze := fun arg : Joint => ((0:Parameter),arg.2)
  have fc : ContinuousAt freeze origin := continuousAt_const.prodMk continuousAt_snd
  have valClose : ∀ᶠ arg in 𝓝 origin, |value arg| - |value (freeze arg)| < loss :=
    (vc.abs.sub (vc.abs.comp (f := freeze) fc)).eventually (gt_mem_nhds (by
      simpa only [Pi.sub_apply,Function.comp_apply,freeze,origin,sub_self] using positive))
  have lenClose : ∀ᶠ arg in 𝓝 origin, length arg - length (freeze arg) < loss :=
    (lc.sub (lc.comp (f := freeze) fc)).eventually (gt_mem_nhds (by
      simpa only [Pi.sub_apply,Function.comp_apply,freeze,origin,sub_self] using positive))
  have zb : SectionBuffer (Section data dim 0) := section_zero data dim ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  filter_upwards [valClose,lenClose,agree,fc.tendsto agree] with arg hv hl here there buf inner bound
  obtain ⟨ve,le⟩ := here buf inner bound
  obtain ⟨vz,lz⟩ := there zb inner bound
  rw [ve,vz] at hv
  rw [le,lz] at hl
  exact ⟨by linarith only [hv],by linarith only [hl]⟩

theorem folded_sharp_center_row_jet_stability : Cartan.Spec.folded_sharp_center_row_jet_stability := by
  intro data dim dimension param tube original fittedMap model loss positive
  have hp : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  obtain ⟨radius,_,outside⟩ := FoldedFrozenCapSource.exterior_radius tube (FoldedRadialRowSection.fitted_descent tube)
  let intervals : Fin 3 → Set ℝ := ![Icc (-radius) radius,Icc 0 wall,Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let window : Set Triple := univ.pi intervals
  have compact : IsCompact window := isCompact_univ_pi (fun index => by fin_cases index <;> exact isCompact_Icc)
  have uniform := compact.eventually_forall_of_forall_eventually (P := closeReadings data dim loss)
    (fun site hs => close_near hp tube positive (hs 1 (mem_univ _)) (abs_le.mpr (hs 2 (mem_univ _))))
  obtain ⟨width,hw,ball⟩ := Metric.eventually_nhds_iff.mp uniform
  refine ⟨width/2,half_pos hw,?_⟩
  intro rows caps close sectionMap buffer profile time label inner offset small
  let pos : Triple := ![time,label,offset]
  by_cases middle : |time| ≤ radius
  · have inWindow : pos ∈ window := by
      intro index _
      fin_cases index
      · exact abs_le.mp middle
      · exact Ioo_subset_Icc_self inner
      · exact abs_le.mp small.le
    obtain ⟨change,size,reps⟩ := FoldedSixJetRowChart.represents_rows (half_pos hw) caps close
    have secEq : Section data dim change = sectionMap := by
      funext beta angle
      apply SquareRoundSpatialModel.round_congr
      exact fun band => reps band _ (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem beta))
    have near : dist change 0 < width := by rw [dist_zero_right]; exact size.trans_lt (half_lt_self hw)
    have h := ball (y := change) near pos inWindow (secEq.symm ▸ buffer) inner small
    change |valueAtPos dim sectionMap pos| ≤ |valueAtPos dim (fitted data (parameter dim)) pos| + loss ∧
      slopeAtPos dim sectionMap pos ≤ slopeAtPos dim (fitted data (parameter dim)) pos + loss
    simpa only [secEq,section_zero] using h
  · obtain ⟨ve,le⟩ := FoldedCenterRowCapGerms.cap_readings tube buffer.radial caps pos (outside time (lt_of_not_ge middle))
    change valueAtPos dim sectionMap pos = valueAtPos dim fittedMap pos at ve
    change slopeAtPos dim sectionMap pos = slopeAtPos dim fittedMap pos at le
    change |valueAtPos dim sectionMap pos| ≤ |valueAtPos dim fittedMap pos| + loss ∧
      slopeAtPos dim sectionMap pos ≤ slopeAtPos dim fittedMap pos + loss
    rw [ve,le]
    exact ⟨le_add_of_nonneg_right positive.le,le_add_of_nonneg_right positive.le⟩

end Cartan.Proof
