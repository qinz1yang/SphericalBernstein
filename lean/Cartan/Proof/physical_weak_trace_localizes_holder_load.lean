import Cartan.Spec.physical_weak_trace_localizes_holder_load
import Cartan.Lib.BoundedSchauderGraphJets

noncomputable section

open Set MeasureTheory

namespace Cartan.Proof

open PhysicalHessianEnergyCore PhysicalDistanceSchauder
open PhysicalSchauderAtlas (ball)

theorem physical_weak_trace_localizes_holder_load :
    Cartan.Spec.physical_weak_trace_localizes_holder_load := by
  intro dim center atlas form rhs sequence localizes signed trace converges patchIndex
  obtain ⟨coeff, realizes⟩ := localizes patchIndex
  obtain ⟨representative, repBound, agrees, repJets⟩ := trace
  obtain ⟨weightBound, _, _, weightJets⟩ := coeff.regular
  let patch := atlas.patch patchIndex
  let load := fun point => coeff.weight point * representative (patch.chart point)
  have ballInThree : ball (dim + 4) 2 ⊆ ball (dim + 4) 3 :=
    Metric.ball_subset_ball (by norm_num)
  have closedInThree : Metric.closedBall (0 : Vec (dim + 4)) 2 ⊆ ball (dim + 4) 3 :=
    Metric.closedBall_subset_ball (by norm_num)
  have chartMem (point) (inside : point ∈ ball (dim + 4) 2) :
      patch.chart point ∈ centerSet dim center := by
    obtain ⟨region, _, image⟩ := patch.image
    have mem : patch.chart point ∈ patch.chart '' ball (dim + 4) 3 :=
      mem_image_of_mem _ (ballInThree inside)
    rw [image] at mem
    exact mem.1
  have loadEq : EqOn load (fun point => coeff.weight point * rhs (patch.chart point))
      (ball (dim + 4) 2) := fun point inside =>
    congrArg (coeff.weight point * ·) (agrees (chartMem point inside))
  have derivativeContinuous : ContinuousOn (fderiv ℝ patch.chart) (ball (dim + 4) 3) :=
    patch.regular.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  obtain ⟨lip, lipBound⟩ := (isCompact_closedBall (0 : Vec (dim + 4)) 2)
    |>.exists_bound_of_continuousOn (derivativeContinuous.mono closedInThree)
  have chartDiff (left) (leftMem : left ∈ ball (dim + 4) 2)
      (right) (rightMem : right ∈ ball (dim + 4) 2) :
      ‖patch.chart left - patch.chart right‖ ≤ |lip| * ‖left - right‖ :=
    (convex_ball (0 : Vec (dim + 4)) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun point inside =>
        (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (ballInThree inside))).differentiableAt
          (by decide))
      (fun point inside => (lipBound point (Metric.ball_subset_closedBall inside)).trans (le_abs_self lip))
      rightMem leftMem
  have repCap (point) : ‖representative point‖ ≤ |repBound| := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (repJets.bounded 0 le_rfl point (mem_univ point)).trans (le_abs_self _)
  have weightCap (point) (inside : point ∈ ball (dim + 4) 2) :
      ‖coeff.weight point‖ ≤ |weightBound| := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (weightJets.bounded 0 le_rfl point inside).trans (le_abs_self _)
  have repDiff (left) (leftMem : left ∈ ball (dim + 4) 2)
      (right) (rightMem : right ∈ ball (dim + 4) 2) :
      ‖representative (patch.chart left) - representative (patch.chart right)‖ ≤
        (|repBound| * |lip| ^ (1 / 8 : ℝ)) * ‖left - right‖ ^ (1 / 8 : ℝ) := by
    have estimate := repJets.holder (patch.chart left) (mem_univ _) (patch.chart right) (mem_univ _)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map] at estimate
    calc
      _ ≤ repBound * ‖patch.chart left - patch.chart right‖ ^ (1 / 8 : ℝ) := estimate
      _ ≤ |repBound| * (|lip| * ‖left - right‖) ^ (1 / 8 : ℝ) :=
        mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (norm_nonneg _) (chartDiff left leftMem right rightMem)
          (by norm_num)) (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
      _ = _ := by rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _), mul_assoc]
  have weightDiff (left) (leftMem : left ∈ ball (dim + 4) 2)
      (right) (rightMem : right ∈ ball (dim + 4) 2) :
      ‖coeff.weight left - coeff.weight right‖ ≤ |weightBound| * ‖left - right‖ ^ (1 / 8 : ℝ) := by
    have estimate := weightJets.holder left leftMem right rightMem
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _))
  let cap : ℝ := |weightBound| * |repBound|
  let variation : ℝ := |weightBound| * (|repBound| * |lip| ^ (1 / 8 : ℝ)) + |weightBound| * |repBound|
  refine ⟨coeff, load, max cap variation, loadEq, ?_, ?_⟩
  · apply BoundedSchauderGraphJets.holderJetBoundZero
    · exact weightJets.regular.continuousOn.mul
        ((continuousOn_univ.mp repJets.regular.continuousOn).comp_continuousOn
          (patch.regular.continuousOn.mono ballInThree))
    · intro point inside
      change ‖coeff.weight point * representative (patch.chart point)‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul (weightCap point inside) (repCap _) (norm_nonneg _) (abs_nonneg _)).trans
        (le_max_left cap variation)
    · intro left leftMem right rightMem
      have split : load left - load right =
          coeff.weight left * (representative (patch.chart left) - representative (patch.chart right)) +
          (coeff.weight left - coeff.weight right) * representative (patch.chart right) := by
        dsimp [load]
        ring
      rw [split]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc
        _ ≤ |weightBound| * ((|repBound| * |lip| ^ (1 / 8 : ℝ)) * ‖left - right‖ ^ (1 / 8 : ℝ)) +
            (|weightBound| * ‖left - right‖ ^ (1 / 8 : ℝ)) * |repBound| :=
          add_le_add
            (mul_le_mul (weightCap left leftMem) (repDiff left leftMem right rightMem)
              (norm_nonneg _) (abs_nonneg _))
            (mul_le_mul (weightDiff left leftMem right rightMem) (repCap _)
              (norm_nonneg _) (by positivity))
        _ = variation * ‖left - right‖ ^ (1 / 8 : ℝ) := by dsimp [variation]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right cap variation) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro probe probeOk
    obtain ⟨test, actionEq, massEq⟩ := realizes probe probeOk
    have integralEq : ballLoad load probe =
        ballLoad (fun point => coeff.weight point * rhs (patch.chart point)) probe :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        (fun point inside => congrArg (· * probe point) (loadEq inside))
    have limit := converges test
    simp only [actionEq, massEq rhs signed ⟨representative, repBound, agrees, repJets⟩] at limit
    simpa only [integralEq] using limit

end Cartan.Proof
