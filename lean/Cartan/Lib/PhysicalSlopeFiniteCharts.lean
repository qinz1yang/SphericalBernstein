import Cartan.Lib.PhysicalSlopeCharts

noncomputable section

open Metric Set Filter
open scoped ContDiff NNReal Topology

namespace Cartan.PhysicalSlopeFiniteCharts

open PhysicalSlopeCharts

theorem finite_chart_control {dim amb count : ℕ} {carrier : Set (Vec amb)}
    (charts : Fin count → BallChart dim amb carrier) (constant : ℝ≥0) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ height : Vec amb → ℝ, ContDiff ℝ 2 height →
      LipschitzOnWith constant height carrier → ∀ strip : ℝ, (∀ point ∈ carrier, |height point| ≤ strip) →
      ∀ index, ContDiffOn ℝ 2 (height ∘ (charts index).param) (ball 0 3) ∧
        TraceInBox strip bound (height ∘ (charts index).param) := by
  have inclusion : closedBall (0 : Vec dim) 3 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have lip (index) : ∃ chartCap : ℝ≥0, LipschitzOnWith chartCap (charts index).param (closedBall 0 3) :=
    ((charts index).paramRegular.mono inclusion).exists_lipschitzOnWith (by norm_num) (convex_closedBall ..) (isCompact_closedBall ..)
  choose chartCap bounded using lip
  refine ⟨↑constant * ∑ index, (chartCap index : ℝ), by positivity, ?_⟩
  intro height smooth heightLip strip short index
  have maps : MapsTo (charts index).param (closedBall 0 3) carrier := by
    intro base inside
    have member := mem_image_of_mem (charts index).param (inclusion inside)
    rw [(charts index).image_eq] at member
    exact member.1
  refine ⟨smooth.comp_contDiffOn (((charts index).paramRegular.of_le (by norm_num)).mono (ball_subset_ball (by norm_num))), ?_⟩
  intro base inside
  refine ⟨short _ (maps (ball_subset_closedBall inside)), ?_⟩
  have gradientNorm := (InnerProductSpace.toDual ℝ (Vec dim)).norm_map (gradient (height ∘ (charts index).param) base)
  rw [toDual_gradient] at gradientNorm
  rw [← gradientNorm]
  have near := mem_of_superset (isOpen_ball.mem_nhds inside) ball_subset_closedBall
  have estimate := norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) near (heightLip.comp (bounded index) maps)
  refine estimate.trans (mul_le_mul_of_nonneg_left ?_ constant.coe_nonneg)
  exact Finset.single_le_sum (fun idx _ => (chartCap idx).coe_nonneg) (Finset.mem_univ index)

end Cartan.PhysicalSlopeFiniteCharts
