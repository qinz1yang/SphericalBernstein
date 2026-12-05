import Cartan.Lib.AxialSupportNeighborhood
import Cartan.Lib.FoldedSupportEulerOperator
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedBufferedVolumeRatio
import Cartan.Lib.FoldedContactDensitySmoothEval
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedAxialRegularSupport

open Folded FoldedCenterPreparation FoldedAxialBarrierContact SharpContinuation FoldedContactFrameCalculus
open FoldedInteriorAngularChart FoldedSupportEulerOperator

set_option maxHeartbeats 800000 in
theorem order_at_regular {data : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) {rows : BandRows} (rowSmooth : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} (chamber : ChamberSmooth height)
    (closed : ClosedJet param (roundSection data rows) height) {value : ℝ × ℝ → ℝ}
    (extension : ExtendsHeight height value) {amp time label : ℝ} (nonzero : amp ≠ 0)
    (contact : Supports value amp (Real.exp time,label)) (interiorLabel : label < Real.pi / 6) :
    let trace := contactTrace (sectionSlice (roundSection data rows)) param
    amp * (trace height time label - trace (trial amp) time label) ≤ 0 := by
  let points := sectionSlice (roundSection data rows)
  let site := (time,label)
  have inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6) := ⟨contact.2.1.1,interiorLabel⟩
  have valid : label ∈ labels := ⟨by linarith [Real.pi_pos, inside.1],inside.2.le⟩
  have box : (Real.exp time,label) ∈ collar := ⟨⟨contact.1.1,contact.1.2.le⟩,⟨inside.1.le,inside.2.le⟩⟩
  have touch : height time label = trial amp time label := (extension.2 time label box).symm.trans contact.2.2.1
  have strip : univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 site :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,inside⟩
  have upperSmooth : ContDiffAt ℝ 2 (uncurry height) site := (chamber.contDiffAt strip).of_le (by simp)
  have trialSmooth : ContDiffAt ℝ 2 (uncurry (trial amp)) site := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => amp * (1 - 4 * Real.exp arg.1 ^ 2)) site
    fun_prop
  have hz : fderiv ℝ (uncurry (trial amp)) site (axisVector 1) = 0 := by
    rw [← partial_eq (trialSmooth.differentiableAt (by decide))]
    exact deriv_const _ _
  let angle := trial amp time label
  have heightBound : |angle| ≤ 1 / 2 ^ 18 := by
    change |trial amp time label| ≤ _
    rw [← touch]
    exact (closed.1 time label valid).trans (by norm_num)
  obtain ⟨lower, lowerPos, estimates⟩ := stretch_at_time buffer
  have curveBound := (estimates time label angle valid heightBound).1
  let state := SignedEulerContact.jet axisVector (uncurry (trial amp)) site
  have column : FoldedContactDensitySmoothEval.angularColumn points site state.2.1 (state.2.2 1) ≠ 0 := by
    change deriv (fun arg => parallelSlice points time arg angle) label +
      fderiv ℝ (uncurry (trial amp)) site (axisVector 1) • _ ≠ 0
    rw [hz, zero_smul, add_zero]
    exact norm_pos_iff.mp (lowerPos.trans_le curveBound)
  have posSmooth := (FoldedEndpointAngularFrame.log_slice tube rowSmooth buffer time valid).1
  have normalSmooth := (FoldedEndpointAngularFrame.log_normal tube rowSmooth buffer time valid).1
  have densitySmooth : ContDiffAt ℝ ∞ (lag points param) state := by
    exact FoldedContactDensitySmoothEval.smooth positive (siteAt := fun arg : ChamberState => arg.1)
      (angle := fun arg => arg.2.1) (radial := fun arg => arg.2.2 0) (angular := fun arg => arg.2.2 1)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) posSmooth normalSmooth column
  have gaps (arg : ℝ) (within : |arg| ≤ 1 / 2 ^ 18) (index : Fin 3) :
      0 < sliceGap (parallelSlice points time label arg) index :=
    (mul_pos lowerPos (FoldedBufferedVolumeRatio.source_gap_positive inside index)).trans_le
      ((estimates time label arg valid within).2 index)
  have scale : 0 ≤ timeWeight param time / timeRate param time := by
    simp only [timeWeight, timeRate, ite_eq_right positive.ne']
    positivity
  have cosPos : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos,inside.1], by linarith [inside.2]⟩
  have baseGaps (index : Fin 3) : 0 < sliceGap (points time label) index := by
    simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using
      gaps 0 (by norm_num) index
  have massSign : 0 ≤ mass points param site := by
    change 0 ≤ (timeWeight param time / timeRate param time * Real.cos (3 * label)) *
      (‖derivAxis 1 points time label‖ * (∏ index : Fin 3, sliceGap (points time label) index) / Real.cos (3 * label))
    exact mul_nonneg (mul_nonneg scale cosPos.le)
      (div_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun index _ => (baseGaps index).le)) cosPos.le)
  exact contact_order (points := points) (param := param) (site := site) (upper := height) (trial := trial amp)
    nonzero touch (AxialSupportNeighborhood.local_max extension contact interiorLabel)
    upperSmooth trialSmooth (densitySmooth.of_le (by simp))
    (mul_nonneg scale (Finset.prod_nonneg fun index _ => (gaps angle heightBound index).le)) massSign

theorem regular_witness {moving : MovingData} {dim : ℕ} (lower : 8 ≤ dim) (tube : BufferedTube moving (parameter dim)) :
    FineCenters moving dim (fun rows force => let sectionMap := roundSection moving rows
      let trace := contactTrace (sectionSlice sectionMap) (parameter dim)
      OnClosedGate dim sectionMap force (fun height => ∀ value, ExtendsHeight height value →
        ∀ amp site, amp ≠ 0 → Supports value amp site → 0 < site.1 → site.2 < Real.pi / 6 →
        ∀ slack : ℝ, 0 < slack → ∃ logq label, regular logq label ∧ dist (Real.exp logq,label) site < slack ∧
          amp * (trace height logq label - trace (trial amp) logq label) < slack)) := by
  have positive : 0 < parameter dim := by
    have large : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cutoff, cutoffPos, prepare⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim lower tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap trace time _ surface height solution closed value extension amp site nonzero contact rad angular slack slackPos
  have cap : SmoothCapRows (fittedRows moving (parameter dim)) rows := fun band =>
    ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := prepare rows cap (fun band => (ready.1 band).2.2)
  have atSite : (Real.exp (Real.log site.1),site.2) = site := by rw [Real.exp_log rad]
  have touch : Supports value amp (Real.exp (Real.log site.1),site.2) := atSite.symm ▸ contact
  refine ⟨Real.log site.1,site.2,⟨(Real.exp_log rad).trans_le contact.1.2.le,contact.2.1.1,angular⟩, ?_, ?_⟩
  · rwa [atSite, dist_self]
  · exact (order_at_regular positive tube (fun band => (cap band).1) buffer solution.smoothHeight
      closed extension nonzero touch angular).trans_lt slackPos

end Cartan.FoldedAxialRegularSupport
