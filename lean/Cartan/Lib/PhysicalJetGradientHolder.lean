import Cartan.Lib.ForcedDivergenceHolder

noncomputable section

open Metric Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)} {firstBound buffer lower upper : ℝ}
  {bounds : ℕ → ℝ} {flux : Jet dim → Space dim} {source : Jet dim → ℝ} {graph : Space dim → ℝ}

theorem ControlledEquation.directionalSlope_le
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    {direction pos : Space dim} (unit : ‖direction‖ ≤ 1) (member : pos ∈ domain) :
    |directionalSlope graph direction pos| ≤ firstBound := by
  calc
    _ ≤ ‖fderiv ℝ graph pos‖ * ‖direction‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ graph pos‖ := mul_le_of_le_one_right (norm_nonneg _) unit
    _ ≤ firstBound := (norm_fderiv_eq_norm_gradient pos).trans_le (control.slope _ member)

theorem ControlledEquation.principal_norm
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (margin : 0 < buffer) {pos : Space dim} (member : pos ∈ domain) (vec : Space dim) :
    ‖slopeDerivative flux (firstJet graph pos) vec‖ ≤ |bounds 1| * ‖vec‖ := by
  have inside := firstJet_mem_jetTube (graph := graph) member margin
  rw [slopeDerivative_apply ((control.coefficients _ inside).1.differentiableAt (by simp))]
  have op := (control.derivatives 1 _ inside).1
  rw [norm_iteratedFDeriv_one] at op
  have estimate := (fderiv ℝ flux (firstJet graph pos)).le_opNorm ((0 : Space dim), (0 : ℝ), vec)
  simp [Prod.norm_def] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right (op.trans (le_abs_self _)) (norm_nonneg _))

theorem ControlledEquation.principal_continuousOn
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (openDomain : IsOpen domain) (margin : 0 < buffer) (vec : Space dim) :
    ContinuousOn (fun pos => slopeDerivative flux (firstJet graph pos) vec) domain := by
  intro pos member
  have inside := firstJet_mem_jetTube (graph := graph) member margin
  have jetReg : ContDiffAt ℝ 2 (firstJet graph) pos :=
    contDiffAt_firstJet (control.regular.contDiffAt (openDomain.mem_nhds member))
  have continuousOp := ((control.coefficients _ inside).1.continuousAt_fderiv (by simp)).comp
    jetReg.continuousAt
  apply (continuousOp.clm_apply (continuousAt_const (y := ((0 : Space dim), (0 : ℝ), vec)))).continuousWithinAt.congr
  intro loc locMem
  exact slopeDerivative_apply ((control.coefficients _ (firstJet_mem_jetTube locMem margin)).1.differentiableAt (by simp)) vec
  exact slopeDerivative_apply ((control.coefficients _ inside).1.differentiableAt (by simp)) vec

theorem ControlledEquation.forcing_contDiffOn
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (openDomain : IsOpen domain) (margin : 0 < buffer) (direction : Space dim) :
    ContDiffOn ℝ 1 (linearizedForcing flux source graph direction) domain := by
  intro pos member
  have regular := control.regular.contDiffAt (openDomain.mem_nhds member)
  have jetReg : ContDiffAt ℝ 2 (firstJet graph) pos := contDiffAt_firstJet regular
  have fluxReg := (control.coefficients _ (firstJet_mem_jetTube member margin)).1
  have opReg := (fluxReg.fderiv_right (m := 1) (by simp)).comp pos (jetReg.of_le (by decide : (1 : ℕ∞ω) ≤ 2))
  have slopeReg : ContDiffAt ℝ 1 (directionalSlope graph direction) pos :=
    (regular.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  exact ((((control.source_regular openDomain margin member).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).smul
    (contDiffAt_const (c := direction))).sub
    (opReg.clm_apply (contDiffAt_const.prodMk (slopeReg.prodMk contDiffAt_const)))).contDiffWithinAt

theorem interior_coordinate_holder (dimension : 2 < dim) (firstBound buffer lower : ℝ)
    (bounds : ℕ → ℝ) (radius : ℝ) (radiusPos : 0 < radius) (heightNonneg : 0 ≤ firstBound)
    (margin : 0 < buffer) (lowerPos : 0 < lower) :
    ∃ exponent : ℝ, 0 < exponent ∧ exponent < 1 ∧ ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (domain : Set (Space dim)) (center : Space dim) (upper : ℝ)
        (flux : Jet dim → Space dim) (source : Jet dim → ℝ) (graph : Space dim → ℝ),
        IsOpen domain → closedBall center radius ⊆ domain →
        ControlledEquation domain firstBound buffer lower upper bounds flux source graph →
        ∀ (index : Fin dim) (left : Space dim), left ∈ ball center (radius / 2) →
        ∀ right ∈ ball center (radius / 2), |gradient graph left index - gradient graph right index| ≤
          constant * ‖left - right‖ ^ exponent := by
  let scale := 2 / lower
  have scalePos : 0 < scale := div_pos two_pos lowerPos
  let cap := scale * |bounds 1|
  let forceBound := scale * (|bounds 0| + |bounds 1| * max 1 firstBound)
  have capNonneg : 0 ≤ cap := mul_nonneg scalePos.le (abs_nonneg _)
  have forceNonneg : 0 ≤ forceBound := mul_nonneg scalePos.le (add_nonneg (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left ..))))
  obtain ⟨exponent, expPos, expLt, constant, constNonneg, estimate⟩ := forced_holder_halfBall
    (dim := dim) (by omega) radiusPos heightNonneg capNonneg forceNonneg
  refine ⟨exponent, expPos, expLt, constant, constNonneg, ?_⟩
  intro domain center upper flux source graph openDomain fits control index
  let direction := axis index
  let value := directionalSlope graph direction
  let principal := fun pos => scale • slopeDerivative flux (firstJet graph pos)
  let forcing := fun pos => scale • linearizedForcing flux source graph direction pos
  have fitsOpen : ball center radius ⊆ domain := ball_subset_closedBall.trans fits
  have unit : ‖direction‖ ≤ 1 := by simp [direction, axis]
  have estimateField := estimate center principal forcing value
  have valueReg (pos) (member : pos ∈ closedBall center radius) : ContDiffAt ℝ 1 value pos :=
    ((control.regular.contDiffAt (openDomain.mem_nhds (fits member))).fderiv_right (m := 1)
      (by decide)).clm_apply contDiffAt_const
  have principalCont (vec : Space dim) : ContinuousOn (fun pos => principal pos vec) (ball center radius) :=
    ((control.principal_continuousOn openDomain margin vec).mono fitsOpen).const_smul scale
  have forceCont : ContinuousOn forcing (ball center radius) :=
    (((control.forcing_contDiffOn openDomain margin direction).mono fitsOpen).continuousOn).const_smul scale
  have ell (pos) (member : pos ∈ ball center radius) (vec : Space dim) :
      2 * ‖vec‖ ^ 2 ≤ inner ℝ vec (principal pos vec) := by
    have start := (control.elliptic _ (firstJet_mem_jetTube (fitsOpen member) margin) vec).1
    change _ ≤ inner ℝ vec (scale • slopeDerivative flux (firstJet graph pos) vec)
    rw [real_inner_smul_right]
    rw [real_inner_comm] at start
    calc
      _ = scale * (lower * ‖vec‖ ^ 2) := by dsimp [scale]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left start scalePos.le
  have prinBound (pos) (member : pos ∈ ball center radius) (vec : Space dim) :
      ‖principal pos vec‖ ≤ cap * ‖vec‖ := by
    change ‖scale • slopeDerivative flux (firstJet graph pos) vec‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg scalePos.le, show cap = scale * |bounds 1| by rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (control.principal_norm margin (fitsOpen member) _) scalePos.le
  have forcingBound (pos) (member : pos ∈ ball center radius) : ‖forcing pos‖ ≤ forceBound := by
    change ‖scale • linearizedForcing flux source graph direction pos‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg scalePos.le]
    apply mul_le_mul_of_nonneg_left _ scalePos.le
    exact (control.linearizedForcing_bound margin (fitsOpen member) unit).trans
      (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_right (le_abs_self _)
        (zero_le_one.trans (le_max_left ..))))
  have valueBound (pos) (member : pos ∈ ball center radius) : |value pos| ≤ firstBound :=
    control.directionalSlope_le unit (fitsOpen member)
  have factor : (fun pos => principal pos (gradient value pos) - forcing pos) =
      fun pos => scale • linearizedField flux source graph direction pos := by
    funext pos
    simp only [principal, forcing, value, linearizedField, ContinuousLinearMap.smul_apply, smul_sub]
  have regular := (control.linearizedField_contDiffOn openDomain margin direction).mono fitsOpen
  have fieldReg : ContDiffOn ℝ 1 (fun pos => principal pos (gradient value pos) - forcing pos) (ball center radius) := by
    rw [factor]; exact regular.const_smul scale
  have fieldEq (pos) (member : pos ∈ ball center radius) :
      fieldDivergence (fun loc => principal loc (gradient value loc) - forcing loc) pos = 0 := by
    rw [factor]
    have diff := (regular.contDiffAt (isOpen_ball.mem_nhds member)).differentiableAt one_ne_zero
    have derivEq : fderiv ℝ (fun loc => scale • linearizedField flux source graph direction loc) pos =
        scale • fderiv ℝ (linearizedField flux source graph direction) pos := (diff.hasFDerivAt.const_smul scale).fderiv
    unfold fieldDivergence
    rw [derivEq]
    simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_eq_zero_of_right scale (control.linearizedField_divergence openDomain margin (fitsOpen member) index)
  simpa only [gradient_coordinate, value, directionalSlope, direction] using
    estimateField valueReg principalCont forceCont ell prinBound forcingBound valueBound fieldReg fieldEq

end Cartan.DivergenceJets
