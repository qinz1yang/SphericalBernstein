import Cartan.Lib.UniformInteriorDerivatives
import Cartan.Lib.ScalarSchauderForms

noncomputable section

open Metric Set InnerProductSpace MeasureTheory DifferentialGeometry.Analysis.Schauder
open scoped ContDiff Topology

namespace Cartan.DivergenceJets.Interior

variable {Index : Type} {dim : ℕ} {site : Index → Space dim} {exponent lower : ℝ}
  {principal : Index → Space dim → Space dim →L[ℝ] Space dim} {forcing : Index → Space dim → Space dim}
  {value : Index → Space dim → ℝ}

def residual (principal : Space dim → Space dim →L[ℝ] Space dim) (forcing : Space dim → Space dim)
    (value : Space dim → ℝ) (pos : Space dim) : Space dim := principal pos (gradient value pos) - forcing pos

def LinearEquation (site : Index → Space dim) (lower : ℝ) (principal : Index → Space dim → Space dim →L[ℝ] Space dim)
    (forcing : Index → Space dim → Space dim) (value : Index → Space dim → ℝ) : Prop :=
  Near site (fun idx pos => (∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (principal idx pos vec) vec) ∧
    fieldDivergence (residual (principal idx) (forcing idx) (value idx)) pos = 0)

theorem gradient_smoothAt {function : Space dim → ℝ} {pos : Space dim} (reg : ContDiffAt ℝ ∞ function pos) :
    ContDiffAt ℝ ∞ (gradient function) pos := (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp pos
      (reg.fderiv_right (by simp))

theorem residual_regular {op : Space dim → Space dim →L[ℝ] Space dim} {rhs : Space dim → Space dim}
    {function : Space dim → ℝ} {pos : Space dim} (opReg : ContDiffAt ℝ ∞ op pos)
    (rhsReg : ContDiffAt ℝ ∞ rhs pos) (valueReg : ContDiffAt ℝ ∞ function pos) :
    ContDiffAt ℝ ∞ (residual op rhs function) pos := (opReg.clm_apply (gradient_smoothAt valueReg)).sub rhsReg

private theorem pair_le (operator : Space dim →L[ℝ] Space dim) (left right : LineJet dim) :
    |principalPair operator left right| ≤ ‖operator‖ * ‖left‖ * ‖right‖ := by
  change |inner ℝ (operator (lineGradient left)) (lineGradient right)| ≤ _
  calc
    _ ≤ ‖operator (lineGradient left)‖ * ‖lineGradient right‖ := abs_real_inner_le_norm ..
    _ ≤ (‖operator‖ * ‖lineGradient left‖) * ‖lineGradient right‖ := by gcongr; exact operator.le_opNorm _
    _ = _ := by rw [norm_lineGradient, norm_lineGradient]

set_option maxHeartbeats 1200000 in
theorem linear_first_gain (dimension : 1 ≤ dim) (expPos : 0 < exponent) (expLt : exponent < 1) (lowerPos : 0 < lower)
    (opBound : Bounded site exponent principal) (sourceBound : Bounded site exponent forcing)
    (valueBound : Bounded site exponent value) (eq : LinearEquation site lower principal forcing value) :
    Jets site exponent 1 value := by
  obtain ⟨opR, opRPos, opM, opMNonneg, hop⟩ := opBound
  obtain ⟨rhsR, rhsRPos, rhsM, rhsMNonneg, hrhs⟩ := sourceBound
  obtain ⟨valR, valRPos, valM, valMNonneg, hval⟩ := valueBound
  obtain ⟨eqR, eqRPos, heq⟩ := eq
  let rad := min (min opR rhsR) (min valR eqR)
  have positive : 0 < rad := lt_min (lt_min opRPos rhsRPos) (lt_min valRPos eqRPos)
  let size := rad / 2
  have sizePos : 0 < size := half_pos positive
  have smaller : size < rad := half_lt_self positive
  have opOn := hop.shrink (show rad ≤ opR from (min_le_left ..).trans (min_le_left ..))
  have rhsOn := hrhs.shrink (show rad ≤ rhsR from (min_le_left ..).trans (min_le_right ..))
  have valOn := hval.shrink (show rad ≤ valR from (min_le_right ..).trans (min_le_left ..))
  have inEq : rad ≤ eqR := (min_le_right ..).trans (min_le_right ..)
  let cap := opM + rhsM + valM
  have opCap : opM ≤ cap := by dsimp [cap]; linarith
  have rhsCap : rhsM ≤ cap := by dsimp [cap]; linarith
  have valCap : valM ≤ cap := by dsimp [cap]; linarith
  obtain ⟨constant, estimate⟩ := legendre_system_interior_c1alpha_estimate dim 1 dimension exponent expPos expLt
    lower cap size lowerPos sizePos
  have localEst (idx : Index) := by
    let encoded := scalarLine ∘ value idx
    have encReg (pos) (member : pos ∈ ball (site idx) rad) : ContDiffAt ℝ ∞ encoded pos :=
      scalarLine.toContinuousLinearEquiv.contDiff.contDiffAt.comp pos (valOn.smooth idx pos member)
    have inc : ball (site idx) size ⊆ ball (site idx) rad := ball_subset_ball smaller.le
    have reg (pos) (member : pos ∈ ball (site idx) size) := valOn.smooth idx pos (inc member)
    have own : ∃ localBound : ℝ, ∀ pos ∈ ball (site idx) size, ∀ loc ∈ ball (site idx) size,
        ‖fderiv ℝ encoded pos - fderiv ℝ encoded loc‖ ≤ localBound * ‖pos - loc‖ ^ exponent := by
      have regDeriv : ContDiffOn ℝ 1 (fderiv ℝ encoded) (ball (site idx) rad) := fun pos member =>
        ((encReg pos member).fderiv_right (by simp)).contDiffWithinAt
      obtain ⟨localBound, estimate⟩ := isLocallyHolderCk_of_contDiffOn_succ (Space dim) (LineJet dim) 0 exponent
        (fderiv ℝ encoded) _ expPos expLt.le isOpen_ball regDeriv (closedBall (site idx) size) (isCompact_closedBall ..)
        (closedBall_subset_ball smaller)
      refine ⟨localBound, fun pos member loc inside => ?_⟩
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] using
        estimate pos (ball_subset_closedBall member) loc (ball_subset_closedBall inside)
    apply estimate (site idx) (fun pos => principalPair (principal idx pos)) (fun pos => forcingPair (forcing idx pos)) encoded
    · intro pos member form
      rw [← norm_lineGradient form]
      exact (heq idx pos (ball_subset_ball inEq (inc member))).1 _
    · intro pos member first second
      exact (pair_le _ first second).trans (by gcongr; exact (opOn.bounded idx pos (inc member)).trans opCap)
    · intro pos member loc inside first second
      have ident : principalPair (principal idx pos) first second - principalPair (principal idx loc) first second =
          principalPair (principal idx pos - principal idx loc) first second := by
        change _ = inner ℝ (principal idx pos (lineGradient first) - principal idx loc (lineGradient first)) (lineGradient second)
        rw [inner_sub_left]; rfl
      rw [ident]
      apply (pair_le _ _ _).trans
      gcongr
      exact (opOn.holder idx pos (inc member) loc (inc inside)).trans (by gcongr)
    · intro pos member loc inside form
      change |inner ℝ (forcing idx pos) (lineGradient form) - inner ℝ (forcing idx loc) (lineGradient form)| ≤ _
      rw [← inner_sub_left]
      apply (abs_real_inner_le_norm ..).trans
      rw [norm_lineGradient]
      gcongr
      exact (rhsOn.holder idx pos (inc member) loc (inc inside)).trans (by gcongr)
    · intro pos member; exact (scalarLine.norm_map _).trans_le ((valOn.bounded idx pos (inc member)).trans valCap)
    · intro pos member; exact ((encReg pos (inc member)).of_le (by simp)).contDiffWithinAt
    · exact own
    · apply scalar_system_weak (openDomain := isOpen_ball)
      · exact fun pos member => (reg pos member).differentiableAt (by simp)
      · exact fun pos member => ((opOn.smooth idx pos (inc member)).clm_apply
          (gradient_smoothAt (reg pos member))).continuousAt.continuousWithinAt
      · exact fun pos member => (rhsOn.smooth idx pos (inc member)).continuousAt.continuousWithinAt
      · intro test testReg compact inside
        have resReg : ContDiffOn ℝ 1 (residual (principal idx) (forcing idx) (value idx)) (ball (site idx) size) :=
          fun pos member => ((residual_regular (opOn.smooth idx pos (inc member)) (rhsOn.smooth idx pos (inc member))
            (reg pos member)).of_le (by simp)).contDiffWithinAt
        change (∫ pos in ball (site idx) size, fderiv ℝ test pos (residual (principal idx) (forcing idx) (value idx) pos)) = 0
        rw [fieldDivergence_weak isOpen_ball resReg testReg compact inside]
        rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_ball
          (fun pos member => by simp [(heq idx pos (ball_subset_ball inEq (inc member))).2])]
        simp
  refine ⟨⟨valR, valRPos, valM, valMNonneg, hval⟩, fun index => ?_⟩
  have inc (idx : Index) : ball (site idx) (size / 2) ⊆ ball (site idx) rad := ball_subset_ball ((half_lt_self sizePos).le.trans smaller.le)
  have unit : ‖axis index‖ = 1 := by simp [axis]
  have act (idx pos) (member : pos ∈ ball (site idx) (size / 2)) :
      fderiv ℝ (scalarLine ∘ value idx) pos (axis index) = scalarLine (coordinate value index idx pos) :=
    congrArg (fun deriv : LineJet dim => deriv (axis index))
      ((scalarLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp pos
        ((valOn.smooth idx pos (inc idx member)).differentiableAt (by simp)).hasFDerivAt).fderiv)
  refine ⟨size / 2, half_pos sizePos, |constant|, abs_nonneg _, ?_, ?_, ?_⟩
  · exact fun idx pos member => ((valOn.smooth idx pos (inc idx member)).fderiv_right (by simp)).clm_apply contDiffAt_const
  · intro idx pos member
    rw [← scalarLine.norm_map (coordinate value index idx pos), ← act idx pos member]
    have norm := (fderiv ℝ (scalarLine ∘ value idx) pos).le_opNorm (axis index)
    rw [unit, mul_one] at norm
    exact norm.trans (((localEst idx).1 pos member).trans (le_abs_self _))
  · intro idx pos member loc inside
    rw [← scalarLine.norm_map (_ - _), map_sub, ← act idx pos member, ← act idx loc inside]
    let difference := fderiv ℝ (scalarLine ∘ value idx) pos - fderiv ℝ (scalarLine ∘ value idx) loc
    have norm := difference.le_opNorm (axis index)
    rw [unit, mul_one] at norm
    exact norm.trans (((localEst idx).2 pos member loc inside).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg (norm_nonneg _) _)))

end Cartan.DivergenceJets.Interior
