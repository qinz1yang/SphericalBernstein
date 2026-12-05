import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.PresentedSlabRayFrame

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedSignedTraceRegularFrame

open Folded FoldedCenterPreparation CoreSlabMeridianRates

abbrev interior := Ioo (-(Real.pi / 6)) (Real.pi / 6)

theorem frame_at {data : MovingData} {rows : BandRows} {param : ℝ} (tube : BufferedTube data param)
    (smooth : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (time : ℝ) {label : ℝ} (valid : label ∈ interior) :
    FoldedContactGram.Frame (sectionSlice (roundSection data rows)) param time label := by
  have inside : label ∈ SharpContinuation.labels := Ioo_subset_Icc_self valid
  have near : ∀ᶠ pair : ℝ × ℝ in 𝓝 (time,label), pair.2 ∈ interior :=
    continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds valid)
  exact FoldedContactRegularFrame.of_regular (site := (time,label)) param
    ((FoldedEndpointAngularFrame.log_slice tube smooth buffer time inside).1.of_le (by simp))
    (near.mono fun pair hz => (FoldedEndpointAngularFrame.log_slice tube smooth buffer pair.1 (Ioo_subset_Icc_self hz)).2)
    (FoldedEndpointAngularFrame.log_immersed buffer time inside)

private theorem source_positive {label : ℝ} (valid : label ∈ interior) (index : Fin 3) :
    0 < sliceGap !₂[Real.cos label, Real.sin label, 0] index := by
  fin_cases index
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [valid.1,Real.pi_pos],by linarith [valid.2,Real.pi_pos]⟩
  · change 0 < Real.cos label + √3 * Real.sin label
    have pos : 0 < Real.cos (label - Real.pi / 3) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [valid.1],by linarith [valid.2,Real.pi_pos]⟩
    rw [Real.cos_sub,Real.cos_pi_div_three,Real.sin_pi_div_three] at pos
    linarith
  · change 0 < Real.cos label - √3 * Real.sin label
    have pos : 0 < Real.cos (label + Real.pi / 3) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [valid.1,Real.pi_pos],by linarith [valid.2]⟩
    rw [Real.cos_add,Real.cos_pi_div_three,Real.sin_pi_div_three] at pos
    linarith

theorem gap_positive {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) (time : ℝ)
    {label angle : ℝ} (valid : label ∈ interior) (small : |angle| ≤ 1/2^18) (index : Fin 3) :
    0 < sliceGap (parallelSlice (sectionSlice sectionMap) time label angle) index := by
  obtain ⟨lower,positive,bounds⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  exact (mul_pos positive (source_positive valid index)).trans_le
    ((bounds time label angle (Ioo_subset_Icc_self valid) small).2 index)

theorem stretch_ne {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) {param time label angle : ℝ}
    (frame : FoldedContactGram.Frame (sectionSlice sectionMap) param time label) (valid : label ∈ interior)
    (small : |angle| ≤ 1/2^18) (index : Fin 4) : stretchAt (sectionSlice sectionMap) param time label angle index ≠ 0 := by
  let points := sectionSlice sectionMap
  refine Fin.cases ?_ (fun pole => ?_) index
  · obtain ⟨lower,positive,bounds⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
    have measured := (bounds time label angle (Ioo_subset_Icc_self valid) small).1
    intro zero
    rw [(angular_derivative frame angle).deriv,zero,mul_zero,zero_smul,norm_zero] at measured
    exact positive.not_ge measured
  · have foot : 0 < sliceGap (points time label) pole := by
      simpa [parallelSlice,points] using gap_positive buffer time valid (angle := 0) (by norm_num) pole
    have par := gap_positive buffer time valid small pole
    have eqn : sliceGap (parallelSlice points time label angle) pole =
        stretchAt points param time label angle pole.succ * sliceGap (points time label) pole := by
      rw [FoldedBufferedVolumeRatio.parallel_gap]
      change _ = (Real.cos angle - (-_ / _) * Real.sin angle) * _
      field_simp [foot.ne']; ring
    exact left_ne_zero_of_mul (eqn ▸ par.ne')

end Cartan.FoldedSignedTraceRegularFrame
