import Cartan.Spec.folded_prescribed_frozen_tube_jet_stability
import Cartan.Lib.FoldedFrozenTubeGradient

noncomputable section

open Set Filter Topology

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedSquareTube FoldedInvariantTubeJetMetric FoldedFrozenTubeSamples
open FoldedFrozenTubeLocalChart FoldedFrozenTubeGradient FoldedSixJetRowChart
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows FoldedSlabPrescribedForce.frozenForce

private def holds (data : MovingData) (dim : ℕ) (valueBound gradientBound : ℝ)
    (change : Parameter) (pos : Triple) : Prop := SectionBuffer (Section data dim change) → regular pos → narrow pos →
    |valueAt dim (Section data dim change) pos| ≤ valueBound ∧ gradientAt dim (Section data dim change) pos ≤ gradientBound

private theorem local_transfer {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) (cylinder : CylinderBounds data (parameter dim))
    {loss valueBound gradientBound : ℝ} (positive : 0 < loss)
    (bound : ∀ pos : Triple, regular pos → narrow pos → |valueAt dim (Section data dim 0) pos| ≤ valueBound ∧
      gradientAt dim (Section data dim 0) pos ≤ gradientBound) {pos : Triple}
    (member : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1/2^22) :
    ∀ᶠ arg : Joint in 𝓝 (0,pos), holds data dim (valueBound+loss) (gradientBound+loss) arg.1 arg.2 := by
  obtain ⟨value,length,vc,lc,agree⟩ := gradient_chart dimension tube cylinder member small
  let freeze := fun arg : Joint => ((0:Parameter),arg.2)
  let origin : Joint := (0,pos)
  have fc : ContinuousAt freeze origin := continuousAt_const.prodMk continuousAt_snd
  have values : ∀ᶠ arg in 𝓝 origin, |value arg| - |value (freeze arg)| < loss :=
    (vc.abs.sub (vc.abs.comp (f := freeze) fc)).eventually (gt_mem_nhds (by simpa only [Pi.sub_apply,Function.comp_apply,freeze,origin,sub_self] using positive))
  have lengths : ∀ᶠ arg in 𝓝 origin, length arg - length (freeze arg) < loss :=
    (lc.sub (lc.comp (f := freeze) fc)).eventually (gt_mem_nhds (by simpa only [Pi.sub_apply,Function.comp_apply,freeze,origin,sub_self] using positive))
  have zb : SectionBuffer (Section data dim 0) := section_zero data dim ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  filter_upwards [values,lengths,agree,fc.tendsto agree] with arg valClose lenClose here there buffer valid short
  obtain ⟨va,ga,_⟩ := here buffer valid
  obtain ⟨vf,_,gf⟩ := there zb valid
  obtain ⟨bv,bg⟩ := bound arg.2 valid short
  rw [va,vf] at valClose
  rw [← gf (fitted_metric_unit cylinder valid short)] at lenClose
  exact ⟨by linarith only [valClose,bv],by linarith only [ga,lenClose,bg]⟩

theorem folded_prescribed_frozen_tube_jet_stability : Cartan.Spec.folded_prescribed_frozen_tube_jet_stability := by
  intro moving dim dimension param tube cylinder original loss positive valueBound gradientBound bound
  have ref := (chart_iff dim original valueBound gradientBound).mp bound
  have atZero : ∀ pos : Triple, regular pos → narrow pos → |valueAt dim (Section moving dim 0) pos| ≤ valueBound ∧
      gradientAt dim (Section moving dim 0) pos ≤ gradientBound := by rwa [section_zero]
  let levels := SquarePerturbedCapLevels.middleLevels moving param
  let times := FoldedHessianMeridianUniform.logTime '' levels
  have desc := FoldedRadialRowSection.fitted_descent tube
  have logCont : ContinuousOn FoldedHessianMeridianUniform.logTime levels := by
    intro square hs
    obtain ⟨lo,hi⟩ := SquarePerturbedCapLevels.levels_interior desc hs
    apply ContinuousAt.continuousWithinAt
    unfold FoldedHessianMeridianUniform.logTime
    fun_prop (disch := first | positivity | linarith | exact div_ne_zero lo.ne' (sub_ne_zero.mpr hi.ne'))
  have compactTimes : IsCompact times := (SquarePerturbedCapLevels.compact_levels tube).image_of_continuousOn logCont
  let intervals : Fin 3 → Set ℝ := ![times,Icc (0:ℝ) wall,Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let window : Set Triple := univ.pi intervals
  have compact : IsCompact window := isCompact_univ_pi (fun index => by
    fin_cases index
    · exact compactTimes
    · exact isCompact_Icc
    · exact isCompact_Icc)
  have uniform := compact.eventually_forall_of_forall_eventually (P := holds moving dim (valueBound+loss) (gradientBound+loss))
    (fun site hs => local_transfer dimension tube cylinder positive atZero (hs 1 (mem_univ _)) (abs_le.mpr (hs 2 (mem_univ _))))
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨geomCut,hg,buffers⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  let cutoff := min geomCut (radius/2)
  have hc : 0 < cutoff := lt_min hg (half_pos hr)
  refine ⟨cutoff,hc,?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have buffer := buffers rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  obtain ⟨change,amount,reps⟩ := FoldedSixJetRowChart.represents_rows hc caps close
  have sectionEq : Section moving dim change = roundSection moving rows := by
    funext beta label
    apply SquareRoundSpatialModel.round_congr
    exact fun band => reps band _ (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem beta))
  have near : dist change 0 < radius := by rw [dist_zero_right]; exact amount.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  apply (chart_iff ..).mpr
  intro pos valid short
  by_cases middle : FoldedSlice.targetLevel (pos 0) ∈ levels
  · have inWindow : pos ∈ window := by
      intro index _
      fin_cases index
      · exact ⟨_,middle,FoldedHessianMeridianUniform.logTime_target _⟩
      · exact Ioo_subset_Icc_self valid
      · exact abs_le.mp short.le
    have good := ball (y := change) near pos inWindow (sectionEq.symm ▸ buffer) valid short
    simpa only [sectionEq] using good
  · rw [cap_value dimension tube caps buffer pos valid middle,cap_gradient dimension tube caps buffer pos valid middle]
    obtain ⟨bv,bg⟩ := ref pos valid short
    exact ⟨bv.trans (le_add_of_nonneg_right positive.le),bg.trans (le_add_of_nonneg_right positive.le)⟩

end Cartan.Proof
