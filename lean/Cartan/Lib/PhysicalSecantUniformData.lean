import Cartan.Lib.PhysicalSecantCoefficientBounds

noncomputable section

open Set Metric Filter InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.PhysicalSecantUniformData

open DivergenceJets EllipticRegularity SchauderCompactJetPullback PhysicalSecantJetEquation
open PhysicalSecantCoefficientBounds PhysicalSecantHessianLimit PhysicalSecantDivergence

variable {dim : ℕ}

structure BoxData (box : Set (Jet dim)) (lower cap : ℝ) (flux : Jet dim → Space dim) (source : Jet dim → ℝ) : Prop where
  fluxRegular : ∀ jet ∈ box, ContDiffAt ℝ 1 flux jet
  sourceRegular : ∀ jet ∈ box, ContDiffAt ℝ 1 source jet
  bounded : ∀ jet ∈ box, ‖fderiv ℝ flux jet‖ ≤ cap
  derivativeLip : ∀ left ∈ box, ∀ right ∈ box, ‖fderiv ℝ flux left - fderiv ℝ flux right‖ ≤ cap * ‖left - right‖
  sourceLip : ∀ left ∈ box, ∀ right ∈ box, ‖source left - source right‖ ≤ cap * ‖left - right‖
  elliptic : ∀ jet ∈ box, ∀ vector, lower * ‖vector‖ ^ 2 ≤ inner ℝ (slopeDerivative flux jet vector) vector

def dataCap (dim : ℕ) (bound cap : ℝ) :=
  let cost := 4 * max 1 bound
  max bound (max (cap * ‖insertSlope dim‖) (max (cap * cost * ‖insertSlope dim‖)
    (cap * cost + cap * cost + cap * cost * max 1 bound)))

theorem uniform_data {domain : Set (Space dim)} {height bound lower cap exponent : ℝ}
    {flux : Jet dim → Space dim} {source : Jet dim → ℝ} {graph : Space dim → ℝ}
    (expPos : 0 < exponent) (expLe : exponent ≤ 1) (boundPos : 0 ≤ bound) (capPos : 0 ≤ cap)
    (data : BoxData (jetBox dim height bound) lower cap flux source)
    (jetBound : HolderJetBound (ball 0 2) 1 exponent bound graph)
    (strip : ∀ point ∈ ball (0 : Space dim) 2, |graph point| ≤ height)
    {direction : Space dim} (unit : ‖direction‖ = 1) {step : ℝ} (positive : 0 < step)
    (inside : ∀ point ∈ domain, ∀ offset ∈ Icc 0 step, point + offset • direction ∈ ball 0 2) :
    let principal := PhysicalSecantJetEquation.principal flux graph direction step
    let force := forcing flux source graph direction step
    let limit := dataCap dim bound cap
    (∀ point ∈ domain, ∀ vector, lower * ‖vector‖ ^ 2 ≤ inner ℝ (principal point vector) vector) ∧
    (∀ point ∈ domain, ‖principal point‖ ≤ limit) ∧
    (∀ left ∈ domain, ∀ right ∈ domain, ‖principal left - principal right‖ ≤ limit * ‖left - right‖ ^ exponent) ∧
    (∀ left ∈ domain, ∀ right ∈ domain, ‖force left - force right‖ ≤ limit * ‖left - right‖ ^ exponent) ∧
    (∀ point ∈ domain, |difference graph direction step point| ≤ limit) := by
  let box := jetBox dim height bound
  have convex : Convex ℝ box := (convex_closedBall ..).prod ((convex_Icc ..).prod (convex_closedBall ..))
  let cost := 4 * max 1 bound
  let linear := averagedFlux flux graph direction step
  let quot := difference graph direction step
  let sourceField := source ∘ firstJet graph
  let slopeField := fun point => fderiv ℝ graph point direction
  have memb (point) (hm : point ∈ ball (0 : Space dim) 2) := firstJet_mem jetBound strip hm
  have zeroMem (point) (hm : point ∈ domain) : point ∈ ball (0 : Space dim) 2 := by
    simpa using inside point hm 0 (left_mem_Icc.mpr positive.le)
  have endMem (point) (hm : point ∈ domain) := inside point hm step (right_mem_Icc.mpr positive.le)
  have smooth (point) (hm : point ∈ ball (0 : Space dim) 2) := jetBound.regular.contDiffAt (isOpen_ball.mem_nhds hm)
  have slopeCont : ContinuousOn slopeField (ball (0 : Space dim) 2) := fun point hm =>
    (((smooth point hm).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have sourceCont : ContinuousOn sourceField (ball (0 : Space dim) 2) := fun point hm =>
    ((data.sourceRegular _ (memb point hm)).continuousAt.comp (contDiffAt_firstJet (order := 0) (smooth point hm)).continuousAt).continuousWithinAt
  have regularAlong (point) (hm : point ∈ domain) (offset) (ho : offset ∈ Icc 0 step) :=
    smooth _ (inside point hm offset ho)
  have secEq (point) (hm : point ∈ domain) := difference_eq_average positive (regularAlong point hm)
  have normSlope (point) (hm : point ∈ ball (0 : Space dim) 2) : ‖fderiv ℝ graph point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_one] using jetBound.bounded 1 le_rfl point hm
  have valBound (point) (hm : point ∈ domain) : |quot point| ≤ bound := by
    change ‖difference graph direction step point‖ ≤ bound
    rw [secEq point hm]
    apply norm_average_le positive
    intro offset hOff
    simpa only [unit, mul_one] using ((fderiv ℝ graph (point + offset • direction)).le_opNorm direction).trans
      (mul_le_mul_of_nonneg_right (normSlope _ (inside point hm offset hOff)) (norm_nonneg direction))
  have jets (left) (hl : left ∈ domain) (right) (hr : right ∈ domain) (offset) (ho : offset ∈ Icc 0 step) :
      ‖firstJet graph (left + offset • direction) - firstJet graph (right + offset • direction)‖ ≤ cost * ‖left-right‖ ^ exponent := by
    simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using
      trace_dist_bound jetBound expPos expLe boundPos (inside left hl offset ho) (inside right hr offset ho)
  have linBound (point) (hm : point ∈ domain) : ‖linear point‖ ≤ cap :=
    derivative_bound convex (memb point (zeroMem point hm)) (memb _ (endMem point hm)) data.bounded
  have linVar (left) (hl : left ∈ domain) (right) (hr : right ∈ domain) :
      ‖linear left - linear right‖ ≤ (cap * cost) * ‖left-right‖ ^ exponent := by
    rw [mul_assoc]
    apply derivative_difference_bound convex data.fluxRegular capPos data.derivativeLip
      (memb left (zeroMem left hl)) (memb _ (endMem left hl)) (memb right (zeroMem right hr)) (memb _ (endMem right hr))
    · simpa using jets left hl right hr 0 (left_mem_Icc.mpr positive.le)
    · exact jets left hl right hr step (right_mem_Icc.mpr positive.le)
  have traceCont (field : Space dim → ℝ)
      (continuous : ContinuousOn field (ball 0 2)) (point) (hm : point ∈ domain) :
      ContinuousOn (fun offset : ℝ => field (point + offset • direction)) (Icc 0 step) :=
    continuous.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn (inside point hm)
  have valVar (left) (hl : left ∈ domain) (right) (hr : right ∈ domain) :
      ‖quot left - quot right‖ ≤ cost * ‖left-right‖ ^ exponent := by
    change ‖difference graph direction step left - difference graph direction step right‖ ≤ _
    rw [secEq left hl, secEq right hr]
    apply norm_average_sub_le positive (traceCont slopeField slopeCont left hl) (traceCont slopeField slopeCont right hr)
    intro offset ho
    let base := left + offset • direction
    let other := right + offset • direction
    have cmp := (fderiv ℝ graph base - fderiv ℝ graph other).le_opNorm direction
    rw [unit, mul_one] at cmp
    apply cmp.trans
    have normEq : ‖fderiv ℝ graph base - fderiv ℝ graph other‖ = ‖gradient graph base - gradient graph other‖ := by
      change _ = ‖(toDual ℝ (Space dim)).symm _ - (toDual ℝ (Space dim)).symm _‖
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [normEq]
    apply le_trans _ (jets left hl right hr offset ho)
    change _ ≤ max _ (max _ ‖gradient graph base - gradient graph other‖)
    exact (le_max_right ..).trans (le_max_right ..)
  have forceVar (left) (hl : left ∈ domain) (right) (hr : right ∈ domain) :
      ‖average sourceField direction step left - average sourceField direction step right‖ ≤ cap * cost * ‖left-right‖ ^ exponent := by
    apply norm_average_sub_le positive (traceCont sourceField sourceCont left hl) (traceCont sourceField sourceCont right hr)
    intro offset ho
    rw [mul_assoc]
    exact (data.sourceLip _ (memb _ (inside left hl offset ho)) _ (memb _ (inside right hr offset ho))).trans
      (mul_le_mul_of_nonneg_left (jets left hl right hr offset ho) capPos)
  let args := fun point => (direction, quot point, (0 : Space dim))
  have argsBound (point) (hm : point ∈ domain) : ‖args point‖ ≤ max 1 bound := by
    simp only [args, Prod.norm_def, unit, Real.norm_eq_abs, norm_zero, max_le_iff]
    exact ⟨le_max_left .., (valBound point hm).trans (le_max_right ..), boundPos.trans (le_max_right ..)⟩
  have argsVar (left right) : ‖args left - args right‖ = ‖quot left - quot right‖ := by simp [args, Prod.norm_def]
  refine ⟨fun point hm vector => mean_elliptic convex data.fluxRegular (memb _ (zeroMem point hm))
    (memb _ (endMem point hm)) data.elliptic vector, ?_, ?_, ?_, ?_⟩
  · intro point hm
    exact ((linear point).opNorm_comp_le (insertSlope dim)).trans ((mul_le_mul_of_nonneg_right (linBound point hm)
      (norm_nonneg _)).trans ((le_max_left ..).trans (le_max_right ..)))
  · intro left hl right hr
    change ‖(linear left).comp _ - (linear right).comp _‖ ≤ _
    rw [← ContinuousLinearMap.sub_comp]
    apply ((linear left - linear right).opNorm_comp_le (insertSlope dim)).trans
    calc
      _ ≤ (cap * cost * ‖left-right‖ ^ exponent) * ‖insertSlope dim‖ := by gcongr; exact linVar left hl right hr
      _ = (cap * cost * ‖insertSlope dim‖) * ‖left-right‖ ^ exponent := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro left hl right hr
    let power := ‖left-right‖ ^ exponent
    have powerNonneg : 0 ≤ power := Real.rpow_nonneg (norm_nonneg _) _
    have decomposition : forcing flux source graph direction step left - forcing flux source graph direction step right =
        (average sourceField direction step left - average sourceField direction step right) • direction -
        (linear left (args left - args right) + (linear left - linear right) (args right)) := by
      simp only [forcing, sourceField, sub_smul, map_sub, sub_apply, linear, args, quot]
      abel
    rw [decomposition]
    apply (norm_sub_le ..).trans
    rw [norm_smul, unit, mul_one]
    have firstTerm := (linear left).le_opNorm (args left - args right)
    rw [argsVar] at firstTerm
    have firstBound := firstTerm.trans (mul_le_mul (linBound left hl) (valVar left hl right hr) (norm_nonneg _) capPos)
    have secondBound := ((linear left-linear right).le_opNorm (args right)).trans
      (mul_le_mul (linVar left hl right hr) (argsBound right hr) (norm_nonneg _)
        (by dsimp [cost]; positivity))
    apply (add_le_add (forceVar left hl right hr) ((norm_add_le ..).trans (add_le_add firstBound secondBound))).trans
    calc
      _ = (cap * cost + cap * cost + cap * cost * max 1 bound) * power := by dsimp [power]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)) powerNonneg
  · exact fun point hm => (valBound point hm).trans (le_max_left ..)

end Cartan.PhysicalSecantUniformData
