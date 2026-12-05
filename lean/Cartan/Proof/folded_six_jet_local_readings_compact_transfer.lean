import Cartan.Spec.folded_six_jet_local_readings_compact_transfer
import Cartan.Lib.FoldedBufferRadialRecovery
import Cartan.Lib.FoldedCapRowCurvatureControl

open Set Filter Topology

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedCayleyMatrixScalarChart

attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem folded_six_jet_local_readings_compact_transfer :
    Cartan.Spec.folded_six_jet_local_readings_compact_transfer := by
  intro moving dim dimension param tube quantity localReadings window compactWindow error positive
  have zeroSection : sectionAt moving param 0 = roundSection moving (fittedRows moving param) := by
    rw [sectionAt, rowsAt_zero]
  have zeroBuffer : SectionBuffer (sectionAt moving param 0) :=
    zeroSection.symm ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  let intervals : Fin 3 → Set ℝ :=
    ![window, Icc 0 (Real.pi / 6), Icc (-(1 / 2 ^ 22 : ℝ)) (1 / 2 ^ 22)]
  let box : Set (Coords 3) := univ.pi intervals
  have compactBox : IsCompact box := isCompact_univ_pi fun index => by
    fin_cases index
    · exact compactWindow
    · exact isCompact_Icc
    · exact isCompact_Icc
  have uniform : ∀ᶠ change : Parameter in 𝓝 0, ∀ site ∈ box,
      SectionBuffer (sectionAt moving param change) → FoldedFrozenJetWindow.Regular site →
      |quantity (sectionAt moving param change) site - quantity (sectionAt moving param 0) site| ≤ error := by
    apply compactBox.eventually_forall_of_forall_eventually
    intro site member
    have closed : closedSample site := ⟨member 1 (mem_univ _), abs_le.mpr (member 2 (mem_univ _))⟩
    obtain ⟨reading, continuousReading, represents⟩ := localReadings site closed
    let freeze := fun arg : Parameter × Coords 3 => ((0 : Parameter), arg.2)
    have continuousFreeze : ContinuousAt freeze (0, site) := continuousAt_const.prodMk continuousAt_snd
    have close : ∀ᶠ arg : Parameter × Coords 3 in 𝓝 (0, site),
        dist (reading arg) (reading (freeze arg)) < error :=
      (continuousReading.dist (continuousReading.comp (f := freeze) continuousFreeze)).eventually_lt_const
        (by simpa only [Function.comp_apply, freeze, dist_self] using positive)
    filter_upwards [close, represents, continuousFreeze.tendsto represents] with arg small here frozen buffer regular
    rw [Real.dist_eq, here buffer regular, frozen zeroBuffer regular] at small
    exact small.le
  obtain ⟨radius, radiusPos, inBall⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨bufferCut, bufferPos, buffers⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  let cutoff := min bufferCut (radius / 2)
  have cutoffPos : 0 < cutoff := lt_min bufferPos (half_pos radiusPos)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have buffer := buffers rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  obtain ⟨change, normBound, agrees⟩ := FoldedSixJetRowChart.represents_rows cutoffPos caps close
  have sectionEq : sectionAt moving param change = roundSection moving rows := by
    funext angle label
    exact SquareRoundSpatialModel.round_congr angle label fun band => agrees band _
      (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem angle))
  have near : dist change 0 < radius := by
    rw [dist_zero_right]
    exact normBound.trans_lt ((min_le_right ..).trans_lt (half_lt_self radiusPos))
  intro site inWindow regular
  have inBox : site ∈ box := by
    intro index _
    fin_cases index
    · exact inWindow
    · exact Ioo_subset_Icc_self regular.1
    · exact abs_le.mp regular.2.le
  have estimate := inBall (y := change) near site inBox (sectionEq.symm ▸ buffer) regular
  simpa only [sectionEq, zeroSection] using estimate

end Cartan.Proof
