import Cartan.Lib.SharpLevelSignedRayJets
import Cartan.Lib.FoldedOrbitGapReflection
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Filter Topology Real Function
open scoped ContDiff InnerProductSpace

namespace Cartan.SharpLevelPreparedRayGeometry

open Folded FoldedCenterPreparation FoldedSignedAxialSlice FoldedPhysicalParallelCoordinates FoldedSquareInverse
open SharpLevelSignedRayJets FoldedCoreSlab FoldedContactGram CoreSlabMeridianRates

set_option maxHeartbeats 1200000 in
theorem prepared {moving : MovingData} {param : ℝ} {rows : BandRows} (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows)) :
    Geometry (sectionSlice (roundSection moving rows)) param := by
  let points := sectionSlice (roundSection moving rows)
  have smoothRows := fun band => (cap band).1
  have frames (logq label : ℝ) (valid : label ∈ chamber) : Frame points param logq label := by
    apply FoldedContactRegularFrame.of_regular (points := points) (site := (logq,label)) param
    · exact (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq (Ioo_subset_Icc_self valid)).1.of_le (by simp)
    · have nearLabel : ∀ᶠ site : ℝ × ℝ in 𝓝 (logq,label), site.2 ∈ chamber :=
        continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds valid)
      exact nearLabel.mono fun site inside => (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer site.1
        (Ioo_subset_Icc_self inside)).2
    · exact FoldedInteriorAngularChart.tangent_nonzero buffer logq label (Ioo_subset_Icc_self valid)
  obtain ⟨lower,pos,estimate⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have gapPos (label : ℝ) (valid : label ∈ chamber) (pole : Fin 3) : 0 < FoldedSquareTube.sourceGap label pole := by
    rcases lt_trichotomy label 0 with neg | rfl | positive
    · rw [← neg_neg label,FoldedOrbitGapReflection.source_neg]
      exact FoldedBufferedVolumeRatio.source_gap_positive ⟨neg_pos.mpr neg,by linarith [valid.1]⟩ _
    · fin_cases pole <;> norm_num [FoldedSquareTube.sourceGap,sliceGap,gap]
    · exact FoldedBufferedVolumeRatio.source_gap_positive ⟨positive,valid.2⟩ _
  have gaps (logq label : ℝ) (valid : label ∈ chamber) (angle : ℝ) (small : narrow angle) (pole : Fin 3) :
      sliceGap (parallelSlice points logq label angle) pole ≠ 0 :=
    ((mul_pos pos (gapPos label valid pole)).trans_le ((estimate logq label angle (Ioo_subset_Icc_self valid)
        (small.le.trans (by norm_num))).2 pole)).ne'
  refine ⟨frames,?_,gaps⟩
  intro logq label valid angle small index
  refine Fin.cases ?_ (fun pole => ?_) index
  · have jet := angular_derivative (frames logq label valid) angle
    have lowerBound := (estimate logq label angle (Ioo_subset_Icc_self valid) (small.le.trans (by norm_num))).1
    intro zero
    rw [jet.deriv,zero,mul_zero,zero_smul,norm_zero] at lowerBound
    exact pos.not_ge lowerBound
  · have gap := gaps logq label valid angle small pole
    have base : sliceGap (points logq label) pole ≠ 0 := by
      simpa [parallelSlice] using gaps logq label valid 0 (by norm_num [narrow]) pole
    intro zero
    apply gap
    rw [FoldedBufferedVolumeRatio.parallel_gap]
    change cos angle - (-sliceGap (sliceNormal points logq label) pole / sliceGap (points logq label) pole) * sin angle = 0 at zero
    field_simp [base] at zero
    linear_combination zero

theorem signed_clock {param sign : ℝ} (positive : 0 < param) (absSign : |sign| = 1) (logq : ℝ) :
    |sign * timeAt param logq| = AngularCylinder.stripTime param (exp logq) := by
  rw [abs_mul,absSign,one_mul,abs_of_pos (show 0 < timeAt param logq from FoldedLevelRayCalculus.clock_pos positive logq)]
  rfl

theorem presentation_reads {param sign : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ}
    {graph : AngularCylinder.LevelGraph 6} (positive : 0 < param) (absSign : |sign| = 1)
    (pres : FoldedSharpLevelCoordinates.Presentation param sectionMap height graph) :
    Reads (sectionSlice sectionMap) param sign graph.distance := by
  constructor
  intro logq label valid angle small rot
  have facts := pres.on_ray logq label (Ioo_subset_Icc_self valid) angle small rot _ (signed_clock positive absSign logq)
  exact ⟨graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds facts.1),
    graph.angular_unit _ facts.1 facts.2.1,facts.2.2.1⟩

end Cartan.SharpLevelPreparedRayGeometry
