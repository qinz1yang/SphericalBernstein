import Cartan.Lib.FoldedSlabTraceCoordinates
import Cartan.Lib.FoldedSixJetRowChart
import Cartan.Lib.FoldedFittedCenterHessian
import Cartan.Lib.FoldedMeridianUndilation

noncomputable section

namespace Cartan.FoldedFittedForceSampling

open Set Filter Topology Function Folded FoldedSlice FittedSquareLevels

theorem fitted_beta (data : MovingData) (param time label : ℝ) :
    sectionBeta (roundSection data (fittedRows data param)) time label = sourceBeta data param time label := by
  have sets : {radial ∈ Icc (0 : ℝ) 1 | (roundSection data (fittedRows data param)
      (betaAt radial) label 2)^2 = targetLevel time} =
      {radial ∈ Icc (0 : ℝ) 1 | targetSq data param radial label = targetLevel time} := by
    ext radial
    exact and_congr_right fun mem => by rw [fitted_compact, compact_axial_sq data param label mem]
  exact congrArg (fun levels : Set ℝ => betaAt (sInf levels)) sets

theorem source_interior {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (time label : ℝ) :
    sourceBeta data param time label ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  let radial := squareRoot data param (targetLevel time) label
  have level := targetLevel_mem time
  have root := squareRoot_spec tube (Ioo_subset_Ico_self level) label
  have small : radial < 1 := lt_of_le_of_ne root.1.2 (by
    intro eq
    have hz : targetSq data param radial label = targetLevel time := root.2.1
    rw [eq, targetSq_one] at hz
    exact level.1.ne hz)
  have hs : √radial < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using small)
  exact ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr root.1.1), Real.arcsin_lt_pi_div_two.mpr hs⟩

theorem square_coords {beta label : ℝ} (hb : beta ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hl : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    unitSquare (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2) := by
  have one {angle : ℝ} (hp : 0 < angle) (ht : angle < Real.pi / 2) :
      Real.sin angle ^ 2 ∈ Ioo (0 : ℝ) 1 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
    exact ⟨sq_pos_of_pos hs, by nlinarith [Real.sin_sq_add_cos_sq angle, sq_pos_of_pos hc]⟩
  exact ⟨one hb.1 hb.2, one (by linarith [hl.1]) (by linarith [hl.2])⟩

theorem compact_regular {data : MovingData} {param beta label : ℝ} (tube : BufferedTube data param)
    (hb : beta ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ContDiffAt ℝ 4 (uncurry (compactPoint data param)) (beta, label) := by
  let radial := fun pos : ℝ × ℝ => Real.sin pos.1 ^ 2
  have hr : radial (beta,label) ∈ Ioo (0 : ℝ) 1 :=
    (square_coords hb (show Real.pi / 12 ∈ Ioo (0 : ℝ) (Real.pi / 6) by constructor <;> linarith [Real.pi_pos])).1
  have reg := FoldedSixJetRowChart.section_regular (site := (beta,label)) tube (rad := radial)
    (label := Prod.snd) (change := fun _ => 0) (by dsimp [radial]; fun_prop) contDiffAt_snd contDiffAt_const hr
  apply (reg.of_le (show (4 : WithTop ℕ∞) ≤ 6 by decide)).congr_of_eventuallyEq
  have near : ∀ᶠ pos : ℝ × ℝ in 𝓝 (beta,label), pos.1 ∈ Ioo (0 : ℝ) (Real.pi/2) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hb.1 hb.2)
  filter_upwards [near] with pos hpos
  have hs := Real.sin_pos_of_pos_of_lt_pi hpos.1 (by linarith [hpos.2, Real.pi_pos])
  simp only [FoldedSixJetRowChart.sectionAt, FoldedSixJetRowChart.rowsAt_zero, fitted_compact,
    SquareRadialSelector.beta, radial, Real.sqrt_sq hs.le, Real.arcsin_sin (by linarith [hpos.1, Real.pi_pos]) hpos.2.le,
    uncurry]

theorem compact_gaps {data : MovingData} {param time label : ℝ} (tube : BufferedTube data param)
    (hl : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) (idx : Fin 3) :
    gap (compactPoint data param (sourceBeta data param time label) label).ofLp idx ≠ 0 := by
  let point := compactPoint data param (sourceBeta data param time label) label
  let weight := ‖(!₂[point 0, point 1, point 3] : Vec 3)‖⁻¹
  have pos := (tube.regular time label 0 hl (by norm_num)).1.2.2.1 idx
  have transform : sliceGap (angularSlice data param time label) idx = weight * gap point.ofLp idx := by
    fin_cases idx <;> simp [sliceGap, angularSlice, direction, gap, PiLp.smul_apply, weight, point] <;> ring
  change 0 < sliceGap (angularSlice data param time label) idx at pos
  rw [transform] at pos
  exact right_ne_zero_of_mul pos.ne'

theorem margin_of_comparison (data : MovingData) (dim : ℕ) (param : ℝ)
    (force : compactForceBounds data param) (tube : BufferedTube data param) (cyl : CylinderBounds data param)
    (compare : ∀ time : ℝ, Real.exp time ∈ Icc (1 / 3 : ℝ) 12 → ∀ label ∈ Ioo (0 : ℝ) (Real.pi/6),
      let beta := sourceBeta data param time label
      let radial := Real.sin beta ^ 2
      let angular := Real.sin (3 * label) ^ 2
      |FoldedSlabTraceCoordinates.weightedCenter dim param (roundSection data (fittedRows data param)) time label| ≤
        |conversion data param false ![time,label,0,0,0,0] * (√(radial*angular) * strippedTrace data param radial angular)|) :
    ∃ bound : ℝ, bound < 1 / 2 ^ 30 ∧ ∀ time : ℝ, Real.exp time ∈ Icc (1 / 3 : ℝ) 12 →
      ∀ label ∈ Ioo (0 : ℝ) (Real.pi/6),
      |FoldedSlabTraceCoordinates.weightedCenter dim param (roundSection data (fittedRows data param)) time label| ≤ bound := by
  obtain ⟨scalar, gradient, _, _, small, _, bounds⟩ := force.2
  refine ⟨2 * scalar, small, ?_⟩
  intro time ht label hl
  have coords := square_coords (source_interior tube time label) hl
  have val := (bounds _ _ coords).1
  exact (compare time ht label hl).trans (((cyl.conversion time label 0 hl (by norm_num) false _ 0 0).1).trans
    (mul_le_mul_of_nonneg_left val (by norm_num)))

end Cartan.FoldedFittedForceSampling
