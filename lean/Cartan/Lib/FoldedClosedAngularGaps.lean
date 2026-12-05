import Cartan.Lib.FoldedPhysicalParallelCoordinates
import Cartan.Lib.FoldedAffineWallQuotient
import Cartan.Lib.SquareParallelWallReflection

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedClosedAngularGaps

open Folded FoldedCenterPreparation FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedCompactChartRecovery
open FoldedSquareTube FoldedAffineWallQuotient

abbrev wallLabel : ℝ := Real.pi / 6

def wallForm : Parameter →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def rawGap (data : MovingData) (rows : BandRows) (index : Fin 3) (p : Parameter) : ℝ :=
  sliceGap (parallelSlice (signedAngular data rows) p.1 p.2.1 p.2.2) index

def dividedGap (data : MovingData) (rows : BandRows) (index : Fin 3) : Parameter → ℝ :=
  if index = 2 then divide wallForm (-wallLabel) (0, -1, 0) (rawGap data rows 2) else rawGap data rows index

theorem gap_at_wall (data : MovingData) (rows : BandRows) (axis height : ℝ) :
    rawGap data rows 2 (axis, wallLabel, height) = 0 := by
  unfold rawGap
  rw [parallel_at_square]
  exact SquareParallelWallReflection.wall_gap_zero _ _ _ _ _ _ FoldedOrbitGapForms.source_wall

theorem gap_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {p : Parameter} (axis : p.1 ^ 2 < 1) (label : p.2.1 ∈ labels) (height : |p.2.2| ≤ 1 / 2 ^ 18) (index : Fin 3) :
    ContDiffAt ℝ ∞ (dividedGap data rows index) p := by
  have chartReg := (signed_chart_regular tube rows cap buffer p axis label height).1
  have gapReg (i : Fin 3) : ∀ᶠ arg in 𝓝 p, ContDiffAt ℝ ∞ (rawGap data rows i) arg := by
    filter_upwards [chartReg] with arg smooth
    have hv := (contDiffAt_piLp 2).mp smooth.snd
    fin_cases i
    · exact hv 0
    · exact (hv 0).add (contDiffAt_const.mul (hv 1))
    · exact (hv 0).sub (contDiffAt_const.mul (hv 1))
  by_cases collapsed : index = 2
  · rw [dividedGap, if_pos collapsed]
    apply divide_smooth _ _ _ (show wallForm (0, -1, 0) = 1 by change -(-1 : ℝ) = 1; simp) (gapReg 2)
    apply Eventually.of_forall
    rintro ⟨v, z, h⟩ eq
    change -z = -wallLabel at eq
    rw [neg_inj] at eq
    subst z
    exact gap_at_wall data rows v h
  · simp only [dividedGap, collapsed, ite_false]
    exact (gapReg index).self_of_nhds

theorem dividedGap_interior (data : MovingData) (rows : BandRows) {p : Parameter} (outside : p.2.1 ≠ wallLabel) :
    dividedGap data rows 2 p = rawGap data rows 2 p / (wallLabel - p.2.1) := by
  change (if (-p.2.1) = -wallLabel then _ else _ / (-p.2.1 - -wallLabel)) = _
  rw [if_neg (mt neg_inj.mp outside), sub_neg_eq_add, neg_add_eq_sub]

theorem gap_lower {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows)) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ p : Parameter, p.1 ^ 2 < 1 → p.2.1 ∈ labels → |p.2.2| ≤ 1 / 2 ^ 18 →
      ∀ i : Fin 3, lower * sourceGap p.2.1 i ≤ rawGap data rows i p := by
  obtain ⟨lower, positive, test⟩ := buffer.stretches
  refine ⟨lower, positive, fun p axis label height i => ?_⟩
  rw [rawGap, parallel_at_square]
  exact (test _ ⟨sq_nonneg _, axis⟩ _ label _ height).2 i

theorem dividedGap_positive {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis label height : ℝ} (bound : axis ^ 2 < 1) (inside : label ∈ Icc (0 : ℝ) wallLabel)
    (hb : |height| ≤ 1 / 2 ^ 18) (index : Fin 3) : 0 < dividedGap data rows index (axis, label, height) := by
  obtain ⟨lower, positive, test⟩ := gap_lower buffer
  have within {z : ℝ} (hz : z ∈ Icc (0 : ℝ) wallLabel) : z ∈ labels :=
    ⟨le_trans (by linarith [Real.pi_pos]) hz.1, hz.2⟩
  have edgePos : 0 < wallLabel := by positivity
  have center (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) wallLabel) : lower ≤ dividedGap data rows 2 (axis, z, height) := by
    rw [dividedGap_interior data rows (show z ≠ wallLabel from hz.2.ne), le_div_iff₀ (sub_pos.mpr hz.2)]
    exact (mul_le_mul_of_nonneg_left (FoldedOrbitGapForms.half_source_bounds hz).2.2 positive.le).trans
      (test (axis, z, height) bound (within (Ioo_subset_Icc_self hz)) hb 2)
  by_cases collapsed : index = 2
  · subst index
    by_cases edge : label = wallLabel
    · subst label
      have continuous := (gap_smooth tube rows cap buffer (p := (axis, wallLabel, height)) bound (within inside) hb 2).continuousAt
      have line : Continuous (fun z : ℝ => (axis, z, height)) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
      have tend : Tendsto (fun z => dividedGap data rows 2 (axis, z, height)) (𝓝[<] wallLabel)
          (𝓝 (dividedGap data rows 2 (axis, wallLabel, height))) :=
        (continuous.tendsto.comp (line.tendsto _)).mono_left nhdsWithin_le_nhds
      apply positive.trans_le (ge_of_tendsto tend _)
      filter_upwards [Ioo_mem_nhdsLT edgePos] with z hz using center z hz
    · have strict := inside.2.lt_of_ne edge
      rw [dividedGap_interior data rows (show label ≠ wallLabel from edge)]
      apply div_pos _ (sub_pos.mpr strict)
      have src : 0 < sourceGap label 2 := by
        rw [FoldedOrbitGapForms.source_two]
        exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr strict) (by linarith [inside.1, Real.pi_pos]))
      exact (mul_pos positive src).trans_le (test (axis, label, height) bound (within inside) hb 2)
  · rw [dividedGap, if_neg collapsed]
    have right : label ≤ Real.pi / 6 := inside.2
    have cosPos := Real.cos_pos_of_mem_Ioo (show label ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [inside.1, Real.pi_pos], by linarith [Real.pi_pos]⟩)
    have sinPos := Real.sin_nonneg_of_nonneg_of_le_pi inside.1 (by linarith [Real.pi_pos])
    have src : 0 < sourceGap label index := by
      fin_cases index
      · exact cosPos
      · change 0 < Real.cos label + √3 * Real.sin label
        positivity
      · exact (collapsed rfl).elim
    exact (mul_pos positive src).trans_le (test (axis, label, height) bound (within inside) hb index)

end Cartan.FoldedClosedAngularGaps
