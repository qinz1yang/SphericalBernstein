import Cartan.Lib.PhysicalAreaFiberVariation

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval

namespace Cartan.PhysicalAreaAveragedFiber

open PhysicalDistanceMassForms PhysicalAreaFiberCalculus PhysicalAreaFiberVariation

variable {size : ℕ}

def RegularSegment (curv : Fin size → ℝ) (height : Jet size) :=
  ∀ scale ∈ Icc (0 : ℝ) 1, ∀ index, parallelFactor curv (scale • height).1 index ≠ 0

def average (curv : Fin size → ℝ) (height : Jet size) : Jet size →L[ℝ] Jet size →L[ℝ] ℝ :=
  ∫ scale in (0 : ℝ)..1, secondMap (curv, scale • height)

theorem along_continuous {curv : Fin size → ℝ} {height : Jet size} (regular : RegularSegment curv height) :
    ContinuousOn (fun scale : ℝ => secondMap (curv, scale • height)) [[0, 1]] := by
  rw [uIcc_of_le zero_le_one]
  intro scale hs
  have path : ContinuousAt (fun t : ℝ => (curv, t • height)) scale := by fun_prop
  have cont := ContinuousAt.comp (f := fun t : ℝ => (curv, t • height))
    (secondMap_continuousAt (pair := (curv, scale • height)) (regular _ hs)) path
  exact cont.continuousWithinAt

theorem along_apply {curv : Fin size → ℝ} {height : Jet size} (regular : RegularSegment curv height)
    (left right : Jet size) : ContinuousOn (fun scale : ℝ => second curv (scale • height) left right) [[0, 1]] :=
  ((along_continuous regular).clm_apply continuousOn_const).clm_apply continuousOn_const

theorem average_apply {curv : Fin size → ℝ} {height : Jet size} (regular : RegularSegment curv height)
    (left right : Jet size) : average curv height left right = ∫ scale in (0 : ℝ)..1, second curv (scale • height) left right := by
  rw [average, ContinuousLinearMap.intervalIntegral_apply ((along_continuous regular).intervalIntegrable ..),
    ContinuousLinearMap.intervalIntegral_apply (((along_continuous regular).clm_apply continuousOn_const).intervalIntegrable ..)]
  rfl

theorem average_symm {curv : Fin size → ℝ} {height : Jet size} (regular : RegularSegment curv height)
    (left right : Jet size) : average curv height left right = average curv height right left := by
  rw [average_apply regular, average_apply regular]
  exact intervalIntegral.integral_congr fun scale hs => second_symmetric
    (regular scale (by rwa [uIcc_of_le zero_le_one] at hs)) left right

theorem average_height {curv : Fin size → ℝ} {height : Jet size} (regular : RegularSegment curv height)
    (direction : Jet size) : average curv height height direction = first curv height direction - first curv 0 direction := by
  rw [average_apply regular]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun scale : ℝ => first curv (scale • height) direction)
    (fun scale hs => second_line height direction (regular scale (by rwa [uIcc_of_le zero_le_one] at hs)))
    ((along_apply regular height direction).intervalIntegrable ..)

theorem integrate_affine_error {field : ℝ → ℝ} {target energy correction : ℝ}
    (cont : ContinuousOn field [[0, 1]])
    (bound : ∀ scale ∈ Icc (0 : ℝ) 1, |field scale - target| ≤ (15 * scale / 1995 + correction) * energy) :
    |(∫ scale in (0 : ℝ)..1, field scale) - target| ≤ (15 / (2 * 1995) + correction) * energy := by
  have hconst : (∫ _ in (0 : ℝ)..1, target) = target := by simp
  have id : (∫ scale in (0 : ℝ)..1, (15 * scale / 1995 + correction) * energy) =
      (15 / (2 * 1995) + correction) * energy := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul]
    · norm_num [integral_id]
    · exact (show Continuous (fun scale : ℝ => 15 * scale / 1995) by fun_prop).intervalIntegrable ..
    · exact intervalIntegrable_const
  calc
    _ = |∫ scale in (0 : ℝ)..1, field scale - target| := by rw [intervalIntegral.integral_sub (cont.intervalIntegrable ..) intervalIntegrable_const, hconst]
    _ ≤ ∫ scale in (0 : ℝ)..1, |field scale - target| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ _ := (intervalIntegral.integral_mono_on zero_le_one (((cont.sub continuousOn_const).abs).intervalIntegrable ..)
      ((show Continuous (fun scale : ℝ => (15 * scale / 1995 + correction) * energy) by fun_prop).intervalIntegrable ..)
      bound).trans_eq id

theorem average_diagonal {curv : Fin size → ℝ} {height : Jet size} (regular : RegularSegment curv height)
    (size_min : 8 ≤ size) (estimates : HasFiberEstimates size) (potential_cap : fiberPotential curv ≤ 4393)
    (trace_cap : |fiberTrace curv| ≤ 1 / 10 ^ 8) (short : |height.1| ≤ 1 / 320000)
    (gate : gaugeSquare curv height ≤ (1 / 2000 : ℝ) ^ 2) (direction : Jet size) :
    |average curv height direction direction - (‖direction.2‖ ^ 2 - fiberPotential curv * direction.1 ^ 2)| ≤
      (‖direction.2‖ ^ 2 + fiberPotential curv * direction.1 ^ 2) / 256 := by
  rw [average_apply regular]
  have est := (estimates curv potential_cap trace_cap height short gate).1
  have le := integrate_affine_error (along_apply regular direction direction) (fun step hs => by
    simpa only [second_diagonal] using est step hs direction)
  have energy : 0 ≤ ‖direction.2‖ ^ 2 + fiberPotential curv * direction.1 ^ 2 := by unfold fiberPotential; positivity
  exact le.trans ((mul_le_mul_of_nonneg_right (averaged_coefficient size_min trace_cap) energy).trans_eq (by ring))

end Cartan.PhysicalAreaAveragedFiber
