import Cartan.Lib.ChordHeatAreaCalculus
import Cartan.Lib.ChordHeatKernelCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open Cartan.PhysicalChordGauge Cartan.ChordHeatAreaCalculus Cartan.ChordHeatKernelCalculus

namespace Cartan.ChordHeatMomentDerivative

variable {amb half : ℕ} {surface : Set (Vec amb)} {density : Vec amb → ℝ}

theorem speed_continuous (half : ℕ) (anchor : Vec amb) (scale : ℝ) :
    Continuous (speed half anchor scale) := by
  have kernelCont := (kernel_smooth half anchor scale 1).continuous
  unfold speed
  fun_prop

theorem moment_derivative (charts : ClosedCharts half surface) (cont : ContinuousOn density surface)
    (anchor : Vec amb) {scale : ℝ} (pos : 0 < scale) :
    HasDerivAt (moment half surface density anchor)
      (∫ point, density point * speed half anchor scale point ∂areaMeasure half surface) scale := by
  let interval := Icc (scale / 2) (scale + 1)
  have around : interval ∈ 𝓝 scale := Icc_mem_nhds (by linarith) (by linarith)
  have positive : ∀ time ∈ interval, 0 < time := fun time ht => lt_of_lt_of_le (by positivity) ht.1
  let measure := areaMeasure half surface
  let inst : IsFiniteMeasure measure := area_finite charts
  have kernelInt (time : ℝ) : Integrable (fun point => density point * kernel half anchor time point) measure :=
    area_integrable charts (cont.mul (kernel_smooth half anchor time 1).continuous.continuousOn)
  have dcont : ContinuousOn (fun pair : ℝ × Vec amb => density pair.2 * speed half anchor pair.1 pair.2)
      (interval ×ˢ surface) := by
    apply (cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)).mul
    intro pair hp
    have pt : 0 < pair.1 := positive _ hp.1
    apply ContinuousAt.continuousWithinAt
    unfold speed kernel peak
    fun_prop (disch := positivity)
  obtain ⟨bound, bounded⟩ := (isCompact_Icc.prod charts.1).exists_bound_of_continuousOn dcont
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure)
    (F := fun time point => density point * kernel half anchor time point)
    (F' := fun time point => density point * speed half anchor time point)
    (bound := fun _ => bound) around
    (.of_forall fun time => (kernelInt time).aestronglyMeasurable) (kernelInt scale)
    (area_integrable charts (cont.mul (speed_continuous half anchor scale).continuousOn)).aestronglyMeasurable
    ((area_ae_mem charts).mono fun point hp time ht => bounded (time, point) ⟨ht, hp⟩)
    (integrable_const _) (.of_forall fun point time ht => (kernel_time half anchor point
      (positive time ht)).const_mul (density point))).2

end Cartan.ChordHeatMomentDerivative
