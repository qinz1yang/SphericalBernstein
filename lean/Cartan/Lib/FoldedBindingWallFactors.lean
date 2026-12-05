import Cartan.Lib.FoldedBindingContactGerms
import Cartan.Lib.FoldedClosedAngularGaps
import Cartan.Lib.FoldedTestPackedPath

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Cartan.FoldedBindingWallFactors

open Folded FoldedCenterPreparation FoldedClosedAngularGaps FoldedSignedAxialSlice
open FoldedSignedParallelCoordinates FoldedPhysicalParallelCoordinates FoldedBindingContactGerms

theorem parallel_log (data : MovingData) (rows : BandRows) (time : ℝ) :
    parallelSlice (sectionSlice (roundSection data rows)) time =
      parallelSlice (signedAngular data rows) (timeAxis time) := by
  rw [FoldedInteriorAngularChart.parallel_at_logSquare, parallel_at_square, timeAxis_sq]

def gapFactor (data : MovingData) (rows : BandRows) (pos : Parameter) : ℝ :=
  ∏ index : Fin 3, dividedGap data rows index (timeAxis pos.1, pos.2)

theorem gap_factorization (data : MovingData) (rows : BandRows) (time label angle : ℝ) :
    (∏ index : Fin 3, sliceGap (parallelSlice (sectionSlice (roundSection data rows)) time label angle) index) =
      (wall - label) * gapFactor data rows (time, label, angle) := by
  rw [parallel_log]
  let pos : Parameter := (timeAxis time, label, angle)
  change (∏ index : Fin 3, rawGap data rows index pos) = (wall - label) * ∏ index : Fin 3, dividedGap data rows index pos
  simp only [Fin.prod_univ_three]
  rw [show dividedGap data rows 0 pos = rawGap data rows 0 pos from rfl,
    show dividedGap data rows 1 pos = rawGap data rows 1 pos from rfl]
  by_cases edge : label = wall
  · have zero : rawGap data rows 2 pos = 0 := by
      simpa only [pos, edge] using gap_at_wall data rows (timeAxis time) angle
    simp [edge, zero]
  · rw [dividedGap_interior data rows (p := pos) edge]
    change _ = (wall - label) * (_ * (_ / (wall - label)))
    calc
      _ = (rawGap data rows 0 pos * rawGap data rows 1 pos) *
          (rawGap data rows 2 pos / (wall - label) * (wall - label)) := by
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm edge))]
      _ = _ := by ring

theorem gapFactor_smooth {data : MovingData} {rows : BandRows} {param : ℝ}
    (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {pos : Parameter}
    (valid : pos.2.1 ∈ FoldedSquareTube.labels) (height : |pos.2.2| ≤ 1 / 2 ^ 18) :
    ContDiffAt ℝ ∞ (gapFactor data rows) pos := by
  have bound := (timeAxis_sq pos.1).trans_lt (FoldedSquareInverse.logSquare_mem pos.1).2
  have smooth : ContDiffAt ℝ ∞ (fun arg : Parameter => (timeAxis arg.1, arg.2)) pos :=
    (FoldedTestPackedPath.axis_smooth.contDiffAt.comp pos contDiffAt_fst).prodMk contDiffAt_snd
  apply contDiffAt_prod
  intro index _
  exact (gap_smooth tube rows cap buffer (p := (timeAxis pos.1, pos.2)) bound valid height index).comp pos smooth

theorem gapFactor_positive {data : MovingData} {rows : BandRows} {param : ℝ}
    (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {pos : Parameter}
    (inside : pos.2.1 ∈ Icc (0 : ℝ) wall) (height : |pos.2.2| ≤ 1 / 2 ^ 18) :
    0 < gapFactor data rows pos := by
  apply Finset.prod_pos
  intro index _
  exact dividedGap_positive tube rows cap buffer
    ((timeAxis_sq pos.1).trans_lt (FoldedSquareInverse.logSquare_mem pos.1).2) inside height index

theorem divideWall_of_factor {raw factor : ℝ → ℝ} {label : ℝ}
    (identity : ∀ arg, raw arg = (wall - arg) * factor arg)
    (regular : DifferentiableAt ℝ factor label) : divideWall raw label = factor label := by
  by_cases edge : label = wall
  · subst label
    rw [divideWall, ite_eq_left rfl, funext identity]
    have rate : HasDerivAt (fun arg => (wall - arg) * factor arg) _ wall :=
      ((hasDerivAt_const wall wall).sub (hasDerivAt_id wall)).mul regular.hasDerivAt
    simpa using congrArg Neg.neg rate.deriv
  · rw [divideWall, ite_eq_right edge, identity, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm edge))]

theorem divideWall_germ {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {raw : Space → ℝ → ℝ} {factor : Space → ℝ} {label : Space → ℝ} {replace : Space → ℝ → Space}
    (fixed : ∀ point, replace point (label point) = point) (along : ∀ point, Differentiable ℝ (replace point))
    (identity : ∀ point arg, raw point arg = (wall - arg) * factor (replace point arg))
    {base : Space} (regular : ContDiffAt ℝ 2 factor base) :
    (fun point => divideWall (raw point) (label point)) =ᶠ[𝓝 base] factor := by
  filter_upwards [regular.eventually (by decide)] with point smooth
  have diff := smooth.differentiableAt (by decide)
  rw [← fixed point] at diff
  have eq := divideWall_of_factor (identity point) (diff.comp (label point) (along point (label point)))
  simpa only [fixed] using eq

end Cartan.FoldedBindingWallFactors
