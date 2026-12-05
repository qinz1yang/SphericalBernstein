import Cartan.Spec.physical_weak_trace_chart_sobolev_completion
import Cartan.Proof.physical_weak_trace_chart_sobolev_completion.Restriction
import Cartan.Lib.ChartSquaredLpCompletion
import Cartan.Lib.PhysicalTraceGradientClosure

noncomputable section

open MeasureTheory

namespace Cartan.Proof

open PhysicalHessianEnergyCore
open PhysicalSchauderAtlas (ball)
open ChartSquaredLpCompletion PhysicalTraceGradientClosure TraceChartRestriction

theorem physical_weak_trace_chart_sobolev_completion :
    Cartan.Spec.physical_weak_trace_chart_sobolev_completion := by
  intro dim center atlas sequence atlasEnergy cauchy patchIndex
  let fields := fun index => pullback patchIndex (sequence index)
  let gradients := fun index => gradient (fields index)
  let measure := volume.restrict (ball (dim + 4) 2)
  let witness := fun index => DivergenceJets.classicalBallWitness (regular patchIndex (sequence index))
  have fieldsMem (index : ℕ) : MemLp (fields index) 2 measure := (witness index).memLp
  have gradientsMem (index : ℕ) : MemLp (gradients index) 2 measure := (witness index).weakGrad_memLp
  obtain ⟨bound, positive, restrictBound⟩ := atlasEnergy.restriction patchIndex
  have smallEnergy (tolerance : ℝ) (tolerancePos : 0 < tolerance) : ∃ start : ℕ,
      ∀ first ≥ start, ∀ second ≥ start,
        ballEnergy 2 (pullback patchIndex (sequence first - sequence second)) < tolerance := by
    obtain ⟨start, small⟩ := cauchy (tolerance / bound) (div_pos tolerancePos positive)
    refine ⟨start, fun first firstLarge second secondLarge => ?_⟩
    calc
      _ ≤ bound * energySq (sequence first - sequence second) := restrictBound _
      _ < bound * (tolerance / bound) := mul_lt_mul_of_pos_left (small first firstLarge second secondLarge) positive
      _ = tolerance := by field_simp
  obtain ⟨value, valueMem, valueTend, valueSquares⟩ := exists_limit_of_sq_cauchy fieldsMem (by
    intro tolerance tolerancePos
    obtain ⟨start, small⟩ := smallEnergy tolerance tolerancePos
    exact ⟨start, fun first firstLarge second secondLarge =>
      (component_bounds patchIndex (sequence first) (sequence second)).1.trans_lt
        (small first firstLarge second secondLarge)⟩)
  obtain ⟨derivative, derivativeMem, derivativeTend, derivativeSquares⟩ := exists_limit_of_sq_cauchy gradientsMem (by
    intro tolerance tolerancePos
    obtain ⟨start, small⟩ := smallEnergy tolerance tolerancePos
    exact ⟨start, fun first firstLarge second secondLarge =>
      (component_bounds patchIndex (sequence first) (sequence second)).2.trans_lt
        (small first firstLarge second secondLarge)⟩)
  refine ⟨value, derivative, ⟨valueMem, derivativeMem, ?_⟩, ?_⟩
  · exact weakGrad_of_strong_limit Metric.isOpen_ball valueMem derivativeMem fieldsMem gradientsMem
      (fun index => (witness index).isWeakGrad) valueTend derivativeTend
  · exact convergesOnBall_of_sq_limits valueMem derivativeMem fieldsMem gradientsMem valueSquares derivativeSquares

end Cartan.Proof
