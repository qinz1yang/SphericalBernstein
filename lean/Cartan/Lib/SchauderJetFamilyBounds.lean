import Cartan.Lib.SchauderCompactEllipticity
import Cartan.Lib.SchauderCompactJetPullback
import Cartan.Lib.SchauderJetTraceEquation

noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace Cartan.SchauderJetFamilyBounds

open DivergenceJets EllipticRegularity SchauderCompactJetPullback SchauderJetTraceEquation

variable {dim : ℕ} {flux : ℝ → Jet dim → Space dim} {source : ℝ → Jet dim → ℝ}

theorem increase_bound {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {domain : Set (Space dim)} {order : ℕ} {exponent small large : ℝ} {func : Space dim → Target}
    (control : HolderJetBound domain order exponent small func) (larger : small ≤ large) :
    HolderJetBound domain order exponent large func :=
  ⟨control.regular, fun order allowed point member => (control.bounded order allowed point member).trans larger,
    fun left hl right hr => (control.holder left hl right hr).trans
      (mul_le_mul_of_nonneg_right larger (Real.rpow_nonneg (norm_nonneg _) _))⟩

private theorem data_regular {time : ℝ} {jet : Jet dim}
    (fluxReg : ContDiffAt ℝ 2 (Function.uncurry flux) (time,jet))
    (sourceReg : ContDiffAt ℝ 1 (Function.uncurry source) (time,jet)) :
    ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => slopeDerivative (flux pair.1) pair.2) (time,jet) ∧
    ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => remainder (flux pair.1) (source pair.1) pair.2) (time,jet) := by
  let slopes := fun arg : (ℝ × Jet dim) × Space dim => (arg.1.1,(arg.1.2.1,arg.1.2.2.1,arg.2))
  have slopesReg : ContDiff ℝ 2 slopes := by dsimp [slopes]; fun_prop
  have full := fluxReg.comp (f := slopes) ((time,jet),jet.2.2) slopesReg.contDiffAt
  have slopeEval : ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => pair.2.2.2) (time,jet) := by fun_prop
  have slopeReg := full.fderiv (f := fun (pair : ℝ × Jet dim) slope => flux pair.1 (pair.2.1,pair.2.2.1,slope)) slopeEval (by decide)
  let params := fun arg : (ℝ × Jet dim) × Jet dim => (arg.1.1,arg.2)
  have paramsReg : ContDiff ℝ 2 params := by dsimp [params]; fun_prop
  have jets := fluxReg.comp (f := params) ((time,jet),jet) paramsReg.contDiffAt
  have firstReg := jets.fderiv (f := fun (pair : ℝ × Jet dim) arg => flux pair.1 arg)
    (g := Prod.snd) (contDiffAt_snd (n := 1)) (by decide)
  refine ⟨slopeReg, sourceReg.sub (ContDiffAt.sum (fun index _ => ?_))⟩
  have vectorReg : ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => (axis index, pair.2.2.2 index, (0 : Space dim))) (time,jet) := by fun_prop
  have eval := firstReg.clm_apply vectorReg
  exact (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.contDiffAt.comp (time,jet) eval

theorem family_bounds {exponent bound height : ℝ} (positive : 0 < exponent) (power : exponent ≤ 1)
    (nonnegative : 0 ≤ bound)
    (data : ∀ pair ∈ Icc (0 : ℝ) 1 ×ˢ jetBox dim height bound,
      ContDiffAt ℝ 2 (Function.uncurry flux) pair ∧ ContDiffAt ℝ 1 (Function.uncurry source) pair ∧
      (∀ left right, ⟪slopeDerivative (flux pair.1) pair.2 left,right⟫_ℝ =
        ⟪left,slopeDerivative (flux pair.1) pair.2 right⟫_ℝ) ∧
      ∀ vec ≠ 0, 0 < ⟪slopeDerivative (flux pair.1) pair.2 vec,vec⟫_ℝ) :
    ∃ lower upper cap : ℝ, 0 < lower ∧ lower ≤ upper ∧ 0 ≤ cap ∧
      ∀ (time : Icc (0 : ℝ) 1) (graph : Space dim → ℝ),
        ContDiffOn ℝ 2 graph (ball 0 2) → (∀ point ∈ ball 0 2, |graph point| ≤ height) →
        HolderJetBound (ball 0 2) 1 exponent bound graph →
        (∀ point ∈ ball 0 2, divergence (flux time) graph point = source time (firstJet graph point)) →
        let coeff := fun point => slopeDerivative (flux time) (firstJet graph point)
        ∃ rhs : Space dim → ℝ, NondivergenceEquation (ball 0 2) lower upper coeff rhs graph ∧
          (∀ point ∈ ball 0 2, |graph point| ≤ cap) ∧ HolderJetBound (ball 0 2) 0 exponent cap coeff ∧
          HolderJetBound (ball 0 2) 0 exponent cap rhs := by
  let domain := Icc (0 : ℝ) 1 ×ˢ jetBox dim height bound
  let principal := fun pair : ℝ × Jet dim => slopeDerivative (flux pair.1) pair.2
  let force := fun pair : ℝ × Jet dim => remainder (flux pair.1) (source pair.1) pair.2
  have partials (pair) (hm : pair ∈ domain) := data_regular (data pair hm).1 (data pair hm).2.1
  obtain ⟨lower, upper, lowerPos, ordered, elliptic⟩ := SchauderCompactEllipticity.uniform_bounds
    (coeff := principal) (isCompact_Icc.prod (compact_jetBox height bound))
    (fun pair hm => (partials pair hm).1.continuousAt.continuousWithinAt) (fun pair hm => (data pair hm).2.2.2)
  obtain ⟨coeffCap, coeffPos, coeffEstimate⟩ := uniform_pullback principal height (fun pair hm => (partials pair hm).1)
    positive power nonnegative
  obtain ⟨rhsCap, _, rhsEstimate⟩ := uniform_pullback force height (fun pair hm => (partials pair hm).2)
    positive power nonnegative
  let cap := max coeffCap (max rhsCap height)
  refine ⟨lower, upper, cap, lowerPos, ordered, coeffPos.trans (le_max_left ..), ?_⟩
  intro time graph regular strip control equation
  have member (point) (hm : point ∈ ball (0 : Space dim) 2) : ((time : ℝ),firstJet graph point) ∈ domain :=
    ⟨time.property, firstJet_mem control strip hm⟩
  refine ⟨fun point => force (time,firstJet graph point), ⟨regular, fun point hm => (data _ (member point hm)).2.2.1,
    fun point hm => elliptic _ (member point hm), ?_⟩, fun point hm => (strip point hm).trans ((le_max_right ..).trans (le_max_right ..)),
    increase_bound (coeffEstimate time graph control strip) (le_max_left ..),
    increase_bound (rhsEstimate time graph control strip) ((le_max_left ..).trans (le_max_right ..))⟩
  intro point hm
  have reg := regular.contDiffAt (isOpen_ball.mem_nhds hm)
  have joint := (data _ (member point hm)).1
  have sliceReg := joint.comp (f := fun jet : Jet dim => ((time : ℝ),jet)) (firstJet graph point) (contDiffAt_const.prodMk contDiffAt_id)
  exact contraction_eq_remainder reg (sliceReg.differentiableAt (by decide)) (equation point hm)

end Cartan.SchauderJetFamilyBounds
