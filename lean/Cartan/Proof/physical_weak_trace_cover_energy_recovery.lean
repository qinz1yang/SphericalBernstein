import Cartan.Spec.physical_weak_trace_cover_energy_recovery
import Cartan.Lib.SchauderPatchRayCoordinates

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Cartan.Proof

open PhysicalHessianEnergyCore PhysicalSchauderAtlas

theorem physical_weak_trace_cover_energy_recovery :
    Cartan.Spec.physical_weak_trace_cover_energy_recovery := by
  intro dim center atlas strong sequence localValue field bound energy signed jets agrees converges
  obtain ⟨_, _, represent⟩ := strong.traceBound
  obtain ⟨value, onCenter, _⟩ := represent field bound signed jets
  refine ⟨value, ?_⟩
  let target := asTest strong value
  have inclusion : ball (dim + 4) 1 ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have patchLimit (patchIndex : Fin atlas.count) : Tendsto (fun index =>
      ballEnergy 1 ((sequence index - target).val ∘ (atlas.patch patchIndex).chart)) atTop (𝓝 0) := by
    let patch := atlas.patch patchIndex
    let pull (test : Test dim center) := test.val ∘ patch.chart
    have values : EqOn (pull target) (localValue patchIndex) (ball (dim + 4) 1) := by
      intro point inside
      exact (onCenter (SchauderPatchRayCoordinates.chart_mem patch (inclusion inside))).trans
        (agrees patchIndex inside)
    have differentiable (test : Test dim center) {point : Vec (dim + 4)}
        (inside : point ∈ ball (dim + 4) 1) : DifferentiableAt ℝ (pull test) point := by
      have regular : PhysicalDistanceHomotopy.SignedC2 dim center test.val := test.property
      exact (regular.regular.differentiable (by decide) _).comp point
        ((patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (inclusion inside))).differentiableAt
          (by decide))
    have identify (index : ℕ) : ballEnergy 1 (pull (sequence index - target)) =
        ∫ point in ball (dim + 4) 1, (pull (sequence index) point - localValue patchIndex point) ^ 2 +
          ‖gradient (pull (sequence index)) point - gradient (localValue patchIndex) point‖ ^ 2 := by
      unfold ballEnergy
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro point inside
      change (pull (sequence index) point - pull target point) ^ 2 +
        ‖gradient (pull (sequence index) - pull target) point‖ ^ 2 = _
      have subGradient : gradient (pull (sequence index) - pull target) point =
          gradient (pull (sequence index)) point - gradient (pull target) point := by
        simp only [gradient, fderiv_sub (differentiable (sequence index) inside)
          (differentiable target inside), map_sub]
      rw [subGradient, values inside,
        (values.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds inside)).gradient_eq]
    exact Tendsto.congr (fun index => (identify index).symm) (converges patchIndex).2
  have sumLimit : Tendsto (fun index => ∑ patchIndex,
      ballEnergy 1 ((sequence index - target).val ∘ (atlas.patch patchIndex).chart)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun patchIndex _ => patchLimit patchIndex)
  obtain ⟨constant, _, cover⟩ := energy.cover
  have upperLimit := sumLimit.const_mul constant
  rw [mul_zero] at upperLimit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upperLimit
    (fun index => energy.nonneg (sequence index - target)) (fun index => cover (sequence index - target))

end Cartan.Proof
