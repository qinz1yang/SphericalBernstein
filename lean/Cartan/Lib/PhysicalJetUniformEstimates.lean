import Cartan.Lib.PhysicalJetSmoothness
import Cartan.Lib.InteriorSchauderBootstrap
import Cartan.Lib.BufferedCoefficientComposition

noncomputable section

open Metric Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

open Interior

variable {Index : Type} {dim : ℕ} {site : Index → Space dim} {center : Space dim}
  {innerRadius outerRadius firstBound buffer lower upper : ℝ} {bounds : ℕ → ℝ}
  {flux : Index → Jet dim → Space dim} {source : Index → Jet dim → ℝ} {graph : Index → Space dim → ℝ}

set_option maxHeartbeats 1400000 in
theorem uniform_family_estimates (dimension : 2 < dim) (gap : innerRadius < outerRadius)
    (heightNonneg : 0 ≤ firstBound) (bufferPos : 0 < buffer) (lowerPos : 0 < lower)
    (inside : ∀ idx, site idx ∈ ball center innerRadius)
    (control : ∀ idx, ControlledEquation (ball center outerRadius) firstBound buffer lower upper bounds
      (flux idx) (source idx) (graph idx)) (order : ℕ) :
    ∃ constant ≥ 0, ∀ idx, ‖iteratedFDeriv ℝ order (graph idx) (site idx)‖ ≤ constant := by
  let rad := (outerRadius - innerRadius) / 3
  have radPos : 0 < rad := by dsimp [rad]; linarith
  have fits (idx) : closedBall (site idx) rad ⊆ ball center outerRadius := by
    apply closedBall_subset_ball'
    have centerDist := mem_ball.mp (inside idx)
    dsimp [rad]; linarith
  have openFits (idx) : ball (site idx) rad ⊆ ball center outerRadius := ball_subset_closedBall.trans (fits idx)
  have halfFits (idx) : ball (site idx) (rad / 2) ⊆ ball center outerRadius :=
    (ball_subset_ball (half_lt_self radPos).le).trans (openFits idx)
  have smooth (idx pos) (member : pos ∈ ball center outerRadius) :=
    ((control idx).smooth isOpen_ball (by omega) bufferPos lowerPos).contDiffAt (isOpen_ball.mem_nhds member)
  obtain ⟨exponent, expPos, expLt, coeff, coeffNonneg, slopeHolder⟩ := interior_coordinate_holder dimension
    firstBound buffer lower bounds rad radPos heightNonneg bufferPos lowerPos
  have valueBound : Bounded site exponent graph := by
    apply Bounded.of_derivative_bound expPos expLt.le heightNonneg
    refine ⟨rad, radPos, fun idx pos member => ?_⟩
    have big := openFits idx member
    exact ⟨smooth idx pos big, (control idx).height pos big,
      (norm_fderiv_eq_norm_gradient pos).trans_le ((control idx).slope pos big)⟩
  have slopeBound (index : Fin dim) : Bounded site exponent (coordinate graph index) := by
    refine ⟨rad / 2, half_pos radPos, max firstBound coeff, heightNonneg.trans (le_max_left ..), ?_, ?_, ?_⟩
    · intro idx pos member
      exact ((smooth idx pos (halfFits idx member)).fderiv_right (by simp [smoothOrder])).clm_apply contDiffAt_const
    · intro idx pos member
      exact ((control idx).directionalSlope_le (direction := axis index) (by simp [axis]) (halfFits idx member)).trans (le_max_left ..)
    · intro idx pos member loc locMem
      have est := slopeHolder _ (site idx) upper (flux idx) (source idx) (graph idx) isOpen_ball (fits idx)
        (control idx) index pos member loc locMem
      simp only [gradient_coordinate] at est
      exact est.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _))
  let tube := fun idx => jetTube (ball center outerRadius) (graph idx) buffer
  let width := min buffer rad
  have widthPos : 0 < width := lt_min bufferPos radPos
  have buffered : Near site (fun idx pos => ball (firstJet (graph idx) pos) width ⊆ tube idx) := by
    refine ⟨rad, radPos, ?_⟩
    intro idx pos member jet near
    have jetDist := mem_ball.mp near
    have baseDist : dist jet.1 pos ≤ dist jet (firstJet (graph idx) pos) := le_max_left ..
    refine ⟨?_, pos, openFits idx member, jetDist.trans_le (min_le_left ..)⟩
    apply mem_ball.mpr
    have first := dist_triangle jet.1 pos center
    have second := dist_triangle pos (site idx) center
    have third := mem_ball.mp member
    have fourth := mem_ball.mp (inside idx)
    have small : width ≤ rad := min_le_right ..
    dsimp [rad] at *; linarith
  have fluxCoeff : Coefficients tube flux := ⟨fun idx jet mem => ((control idx).coefficients jet mem).1,
    fun num => ⟨|bounds num|, abs_nonneg _, fun idx jet mem => ((control idx).derivatives num jet mem).1.trans (le_abs_self _)⟩⟩
  have sourceCoeff : Coefficients tube source := ⟨fun idx jet mem => ((control idx).coefficients jet mem).2,
    fun num => ⟨|bounds num|, abs_nonneg _, fun idx jet mem => ((control idx).derivatives num jet mem).2.trans (le_abs_self _)⟩⟩
  let principal := fun idx pos => slopeDerivative (flux idx) (firstJet (graph idx) pos)
  let forcing := fun index idx => linearizedForcing (flux idx) (source idx) (graph idx) (axis index)
  have linearEq (index : Fin dim) : LinearEquation site lower principal (forcing index) (coordinate graph index) := by
    refine ⟨rad, radPos, fun idx pos member => ?_⟩
    have big := openFits idx member
    exact ⟨fun vec => ((control idx).elliptic _ (firstJet_mem_jetTube big bufferPos) vec).1,
      (control idx).linearizedField_divergence isOpen_ball bufferPos big index⟩
  have boundedSites (idx) : ‖site idx‖ ≤ |innerRadius| + ‖center‖ := by
    have est := dist_triangle (site idx) center 0
    simp only [dist_zero_right] at est
    linarith [mem_ball.mp (inside idx), le_abs_self innerRadius]
  have all (num : ℕ) : Jets site exponent (num + 1) graph := by
    induction num with
    | zero => exact ⟨valueBound, slopeBound⟩
    | succ num previous =>
      have jetReg : Jets site exponent num (fun idx => firstJet (graph idx)) :=
        (Jets.basePosition num expPos expLt.le boundedSites).prod (previous.pred.prod previous.gradient)
      have fluxReg := fluxCoeff.derivative.compose widthPos buffered jetReg
      have sourceReg := sourceCoeff.compose widthPos buffered jetReg
      let embedding : Space dim →L[ℝ] Jet dim := (ContinuousLinearMap.inr ℝ (Space dim) (ℝ × Space dim)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Space dim))
      have opReg : Jets site exponent num principal := by
        apply (fluxReg.linear (embedding.precomp (Space dim))).congr
        refine ⟨rad, radPos, fun idx pos mem => ?_⟩
        apply ContinuousLinearMap.ext
        intro vec
        exact slopeDerivative_apply (((control idx).coefficients _ (firstJet_mem_jetTube (openFits idx mem) bufferPos)).1.differentiableAt
          (by simp)) vec
      refine ⟨valueBound, fun index => ?_⟩
      have rhsReg : Jets site exponent num (forcing index) := by
        let arg := (Jets.const (site := site) (exponent := exponent) num (axis index)).prod
          ((previous.2 index).prod (Jets.const num (0 : Space dim)))
        exact (sourceReg.linear (ContinuousLinearMap.toSpanSingleton ℝ (axis index))).sub (fluxReg.applyCLM arg)
      exact linear_gain num (by omega) expPos expLt lowerPos opReg rhsReg (slopeBound index) (linearEq index)
  exact (all order).pred.exists_iterated_bound

end Cartan.DivergenceJets
