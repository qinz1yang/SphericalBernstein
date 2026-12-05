import Cartan.Lib.FoldedCayleyHeightBlockReadout
import Cartan.Lib.FoldedCayleyMeridianComparison
import Cartan.Lib.FoldedTubeMetricRank
import Cartan.Lib.FoldedSignedTraceRegularFrame
import Cartan.Lib.CylinderInteriorPartialJets

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedCayleyPreparedBlockGeometry

open Folded FoldedCenterPreparation FoldedInvariantTubeJetMetric FoldedCayleyHeightBlockReadout FoldedCayleyCompactMeridian
open FoldedCayleyOrbitPair FoldedCayleyMeridianComparison FoldedSixJetRowChart FoldedSixJetInverseChart
open FoldedSharpDistanceCharts
open FoldedBarrierRawEuler (wall)

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
attribute [local irreducible] Folded.roundSection Folded.fittedRows Cartan.angularSlice Cartan.tubeMetric

def Splits (pts : Field (Vec 3)) (param : ℝ) (pos : Triple) : Prop :=
  tubeMetric pts param (full pos) = block (metric pts param pos) (fun idx => factor idx ^ 2 * sliceGap (ray pts pos) idx ^ 2) ∧
    heightHessian (tubeMetric pts param) (full pos) = block (hessian pts param pos) (fun idx => factor idx^2 * (sliceGap (vertical pts pos) idx * sliceGap (ray pts pos) idx))

theorem fitted {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {pos : Triple} (inside : pos 1 ∈ Ioo (0:ℝ) wall) (small : |pos 2| ≤ 1/2^18) : Splits (angularSlice data param) param pos := by
  let ref := angularSlice data param
  have buffer := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have zd : FoldedSquareTube.RadialDescent (sectionAt data param 0) := by rw [sectionAt,rowsAt_zero]; exact buffer.radial
  obtain ⟨position,nor,drift,ps,ns,ds,agree⟩ := local_fields hp tube (pos := pos) (Ioo_subset_Icc_self inside)
  obtain ⟨ap,an,ad⟩ := agree.self_of_nhds zd
  rw [points_zero] at ap an ad
  have inclusion : ContDiffAt ℝ 2 (fun sample : Triple => ((0:Parameter),sample)) pos := contDiffAt_const.prodMk contDiffAt_id
  refine readout hp ?_ ((ps.comp (f := fun sample : Triple => ((0:Parameter),sample)) pos inclusion).congr_of_eventuallyEq ap.symm)
    ((ns.comp (f := fun sample : Triple => ((0:Parameter),sample)) pos inclusion).congr_of_eventuallyEq an.symm)
    ((ds.comp (f := fun sample : Triple => ((0:Parameter),sample)) pos inclusion).congr_of_eventuallyEq ad.symm) ?_
  · filter_upwards [(continuous_apply (1:Fin 3)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds inside)] with sample valid
    exact FoldedFittedCenterHessian.fitted_frame tube valid
  · have fr := FoldedFittedCenterHessian.fitted_frame (time := pos 0) tube inside
    have vel : coordinateDeriv (ray ref) pos 2 = FoldedTubeDualCoordinate.heightVelocity ref (pos 0) (pos 1) (pos 2) :=
      (FoldedTubeDualCoordinate.height_derivative ..).deriv
    have independent := fitted_independent tube (Ioo_subset_Icc_self inside) small
    rw [vel] at independent
    apply FoldedTubeMetricRank.posDef (by unfold timeRate; positivity) (CoreSlabMeridianRates.angular_derivative fr _).differentiableAt independent
    obtain ⟨lower,positive,bounds⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
    have low := (bounds (pos 0) (pos 1) (pos 2) (FoldedBarrierFittedRegularity.chamber_mem (Ioo_subset_Icc_self inside)) small).2
    rw [FoldedFittedCenterHessian.fitted_slice] at low
    exact fun idx => (mul_pos positive (FoldedBufferedVolumeRatio.source_gap_positive inside idx)).trans_le (low idx)

theorem prepared {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {pos : Triple} (inside : pos 1 ∈ Ioo (0:ℝ) wall) (small : |pos 2| ≤ 1/2^18) : Splits (sectionSlice (roundSection data rows)) param pos := by
  let pts := sectionSlice (roundSection data rows)
  let proj := fun sample : Triple => (sample 0,sample 1)
  have projSmooth : ContDiffAt ℝ 2 proj pos := by dsimp [proj]; fun_prop
  have valid := FoldedBarrierFittedRegularity.chamber_mem (Ioo_subset_Icc_self inside)
  have ps : ContDiffAt ℝ ∞ (uncurry pts) (proj pos) := (FoldedEndpointAngularFrame.log_slice tube (fun band => (caps band).1) buffer (pos 0) valid).1
  have ns : ContDiffAt ℝ ∞ (uncurry (sliceNormal pts)) (proj pos) := (FoldedEndpointAngularFrame.log_normal tube (fun band => (caps band).1) buffer (pos 0) valid).1
  have point := (ps.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp (f := proj) pos projSmooth
  have normal := (ns.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp (f := proj) pos projSmooth
  have rate := (CylinderInteriorPartialJets.axis_regular (order := 2) 0 (ps.of_le (by simp))).comp (f := proj) pos projSmooth
  have angle : ContDiffAt ℝ 2 (fun sample : Triple => sample 2) pos := by fun_prop
  have clockReg : ContDiffAt ℝ 2 (fun sample : Triple => timeRate param (sample 0)) pos := by unfold timeRate; fun_prop (disch := positivity)
  apply readout hp _ ((angle.cos.smul point).add (angle.sin.smul normal)) ((angle.sin.neg.smul point).add (angle.cos.smul normal))
    (((clockReg.smul rate).inner ℝ normal).neg) (FoldedPrescribedCayleyChart.metric_positive hp tube caps buffer _ _ _ inside small)
  filter_upwards [(continuous_apply (1:Fin 3)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds inside)] with sample hs
  apply FoldedSignedTraceRegularFrame.frame_at tube (fun band => (caps band).1) buffer
  exact ⟨by linarith [Real.pi_pos,hs.1],hs.2⟩

end Cartan.FoldedCayleyPreparedBlockGeometry
