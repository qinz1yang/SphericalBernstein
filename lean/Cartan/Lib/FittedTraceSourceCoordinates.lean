import Cartan.Lib.FittedSquareLevels
import Cartan.Lib.FoldedMeridianFrameRegularity
import Cartan.Lib.FoldedSliceFieldRegularity

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.FittedTraceSourceCoordinates

open Folded FoldedSlice FittedSquareLevels

theorem sine_data {angle : ℝ} (inside : angle ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin angle ∧ Real.sin angle ^ 2 ∈ Ioo (0 : ℝ) 1 ∧
      Real.arcsin (√(Real.sin angle ^ 2)) = angle := by
  have positive := Real.sin_pos_of_pos_of_lt_pi inside.1 (by linarith [inside.2, Real.pi_pos])
  have cosine := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1, Real.pi_pos], inside.2⟩
  exact ⟨positive, ⟨sq_pos_of_pos positive, by nlinarith [Real.sin_sq_add_cos_sq angle, sq_pos_of_pos cosine]⟩,
    by rw [Real.sqrt_sq positive.le, Real.arcsin_sin (by linarith [inside.1, Real.pi_pos]) inside.2.le]⟩

theorem source_square {beta label : ℝ} (inside : interior beta label) :
    unitSquare (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2) :=
  ⟨(sine_data inside.1).2.1, (sine_data (angle := 3 * label) ⟨by linarith [inside.2.1], by linarith [inside.2.2]⟩).2.1⟩

theorem frame_nonzero {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (beta label : ℝ) :
    baseNormal data.base beta label ≠ 0 := by
  have pos := (radial_facts tube label (show Real.sin beta ^ 2 ∈ Icc (0 : ℝ) 1 from
    ⟨sq_nonneg _, Real.sin_sq_le_one _⟩)).1
  rw [← baseNormal_norm_sq] at pos
  rintro h
  simp [h] at pos

theorem unit {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (beta label : ℝ) :
    ‖compactPoint data param beta label‖ = 1 := compactPoint_norm _ _ _ _ (frame_nonzero tube _ _)

theorem regular {data : MovingData} {param beta label : ℝ} (tube : BufferedTube data param)
    (inside : interior beta label) : ContDiffAt ℝ 2 (uncurry (compactPoint data param)) (beta,label) := by
  let site := (beta,label)
  have frame := (FoldedMeridianFrameRegularity.smooth_frame data.base site (frame_nonzero tube beta label)).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  have angle := angle_regular data.seed data.profile (param : ℂ) (site := site)
    (contDiffAt_fst.sin.pow 2) (show ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => Real.sin (3 * arg.2)) site by fun_prop)
    (source_square inside).1
  have re := Complex.reCLM.contDiff.contDiffAt.comp site angle
  simp only [uncurry_def, compactPoint_eq]
  exact (re.cos.smul frame.fst).add (re.sin.smul frame.snd)

theorem recover {data : MovingData} {param beta label : ℝ} (tube : BufferedTube data param)
    (inside : interior beta label) : ∃ time, sourceBeta data param time label = beta := by
  let radial := Real.sin beta ^ 2
  let level := fun arg => targetSq data param arg label
  have hm := (source_square inside).1
  have descent (arg : ℝ) (mem : arg ∈ Icc (0 : ℝ) 1) : derivWithin level (Icc 0 1) arg < 0 :=
    (radial_facts tube label mem).2.2
  have cont : ContinuousOn level (Icc (0 : ℝ) 1) := fun arg ha =>
    (differentiableWithinAt_of_derivWithin_ne_zero (descent arg ha).ne).continuousWithinAt
  have anti : StrictAntiOn level (Icc (0 : ℝ) 1) := strictAntiOn_of_deriv_neg (convex_Icc _ _) cont (by
    intro arg ha
    rw [interior_Icc] at ha
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ha.1 ha.2)]
    exact descent arg (Ioo_subset_Icc_self ha))
  have h0 : level 0 = 1 := targetSq_zero ..
  have h1 : level 1 = 0 := targetSq_one ..
  have mem : level radial ∈ Ioo (0 : ℝ) 1 :=
    ⟨h1 ▸ anti (Ioo_subset_Icc_self hm) (right_mem_Icc.mpr zero_le_one) hm.2,
      h0 ▸ anti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hm) hm.1⟩
  obtain ⟨time, ht⟩ := exists_log mem
  refine ⟨time, ?_⟩
  change betaAt (squareRoot data param (targetLevel time) label) = beta
  rw [ht, ← (squareRoot_spec tube ⟨mem.1.le,mem.2⟩ label).2.2 radial (Ioo_subset_Icc_self hm) rfl]
  exact (sine_data inside.1).2.2

theorem point_data {data : MovingData} {param beta label : ℝ} (tube : BufferedTube data param)
    (inside : interior beta label) : 0 < compactPoint data param beta label 2 ∧
      ∀ index, gap (compactPoint data param beta label).ofLp index ≠ 0 := by
  obtain ⟨time, recoverBeta⟩ := recover tube inside
  constructor
  · rw [compactPoint_axial _ _ _ _ (sine_data inside.1).1.le]
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1.1, Real.pi_pos],inside.1.2⟩)
      (radial_facts tube label (Ioo_subset_Icc_self (source_square inside).1)).2.1
  · let point := compactPoint data param beta label
    have eqn (index : Fin 3) : sliceGap (angularSlice data param time label) index =
        ‖nonaxial point‖⁻¹ * gap point.ofLp index := by
      simp only [angularSlice,recoverBeta]
      fin_cases index <;> simp [nonaxial, point, direction, gap, sliceGap, PiLp.smul_apply] <;> ring
    intro index
    have pos := (tube.regular time label 0 inside.2 (by norm_num)).1.2.2.1 index
    change 0 < sliceGap (angularSlice data param time label) index at pos
    rw [eqn] at pos
    exact (mul_ne_zero_iff.mp pos.ne').2

theorem conversion_at_source {data : MovingData} {param beta label time : ℝ}
    (recoverBeta : sourceBeta data param time label = beta) :
    conversion data param true ![time,label,0,0,0,0] =
      √(1 - (compactPoint data param beta label 2)^2) /
        √(1 - (1 - param) * (compactNormal (compactPoint data param) beta label 2)^2) := by
  simp [conversion, recoverBeta]

end Cartan.FittedTraceSourceCoordinates
