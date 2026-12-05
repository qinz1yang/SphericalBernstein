import Cartan.Spec.folded_buffered_ray_order_injection
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.FoldedMeridianSampling
import Cartan.Lib.FoldedBufferSampleRecovery
import Cartan.Lib.FittedSquareWalls

namespace Cartan.Proof

open Set Folded FoldedTestMeridian FoldedBindingCollar

set_option maxHeartbeats 800000 in
theorem folded_buffered_ray_order_injection : Cartan.Spec.folded_buffered_ray_order_injection := by
  intro moving param positive tube rows regular sectionMap buffer rayMap
  have radialRange := FoldedMeridianSampling.radius_range positive
  have decreasing : StrictAnti (radiusAt param) := by
    intro left right before
    unfold radiusAt
    apply Real.sqrt_lt_sqrt (by positivity)
    apply div_lt_div_of_pos_left positive (by positivity)
    exact add_lt_add_right (Real.exp_lt_exp.mpr (by linarith)) _
  have rayNorm (site : Site) (valid : site.1.2 ∈ SharpContinuation.labels) :
      ‖rayMap site‖ = radiusAt param site.1.1 := by
    change ‖radiusAt param site.1.1 • parallelSlice (sectionSlice sectionMap) _ _ _‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radialRange _).1,
      FoldedEndpointAngularFrame.parallel_unit tube regular buffer _ valid _, mul_one]
  obtain ⟨lower, lowerPos, stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have gapBound (site : Site) (member : site ∈ closedTube) (index : Fin 3) :
      radiusAt param site.1.1 * (lower * FoldedSquareTube.sourceGap site.1.2 index) ≤
        sliceGap (rayMap site) index := by
    change _ ≤ sliceGap (radiusAt param site.1.1 • parallelSlice (sectionSlice sectionMap) _ _ _) index
    rw [FoldedOrbitGapForms.gap_smul]
    exact mul_le_mul_of_nonneg_left
      ((stretch _ _ _ member.1.2 (abs_le.mpr member.2)).2 index) (radialRange _).1.le
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨time, label⟩, height⟩ first ⟨⟨otherTime, otherLabel⟩, otherHeight⟩ second equal
    have normEq : ‖rayMap ((time, label), height)‖ = ‖rayMap ((otherTime, otherLabel), otherHeight)‖ :=
      congrArg norm equal
    rw [rayNorm ((time, label), height) first.1.2,
      rayNorm ((otherTime, otherLabel), otherHeight) second.1.2] at normEq
    have sameTime : time = otherTime := decreasing.injective normEq
    cases sameTime
    dsimp only [rayMap, FoldedTestMeridian.ray] at equal
    have angular : parallelSlice (sectionSlice sectionMap) time label height =
        parallelSlice (sectionSlice sectionMap) time otherLabel otherHeight :=
      (smul_right_inj (radialRange time).1.ne').mp equal
    rw [FoldedInteriorAngularChart.parallel_at_logSquare sectionMap time] at angular
    have level := FoldedSquareInverse.logSquare_mem time
    have samePair := buffer.injective _ ⟨level.1.le, level.2⟩
      (x₁ := (label, height)) (x₂ := (otherLabel, otherHeight))
      ⟨first.1.2, first.2⟩ ⟨second.1.2, second.2⟩ angular
    exact congrArg (fun pair : ℝ × ℝ => ((time, pair.1), pair.2)) samePair
  · intro site inside
    have closed : site ∈ closedTube :=
      ⟨⟨inside.1.1, Ioo_subset_Icc_self inside.1.2⟩, Ioo_subset_Icc_self inside.2⟩
    constructor
    · rw [rayNorm site closed.1.2]
      exact radialRange _
    · intro index
      have interiorLabel : site.1.2 ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6) := inside.1.2
      have cosinePos : 0 < Real.cos (3 * site.1.2) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [interiorLabel.1], by linarith [interiorLabel.2]⟩
      have sourcePos : 0 < FoldedSquareTube.sourceGap site.1.2 index :=
        lt_of_le_of_ne (FoldedBufferSampleRecovery.source_gap_nonneg closed.1.2 index)
          (fun zero => cosinePos.ne' (FittedSquareWalls.cos_three_of_gap_zero _ index zero.symm))
      exact (mul_pos (radialRange _).1 (mul_pos lowerPos sourcePos)).trans_le (gapBound site closed index)
  · intro site member index
    have sourceNonneg := FoldedBufferSampleRecovery.source_gap_nonneg member.1.2 index
    exact (mul_nonneg (radialRange _).1.le (mul_nonneg lowerPos.le sourceNonneg)).trans (gapBound site member index)

end Cartan.Proof
