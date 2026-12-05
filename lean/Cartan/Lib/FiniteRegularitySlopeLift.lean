import Cartan.Lib.FiniteRegularitySlopeEquation
import Cartan.Lib.ClassicalDivergenceHolder
import Cartan.Lib.ForcedDivergenceLift
import Cartan.Lib.ScalarSchauderForms

noncomputable section

open MeasureTheory Metric Set InnerProductSpace
open scoped Topology ContDiff

namespace Cartan.FiniteRegularitySlopeLift

open DivergenceJets DivergenceJets.Lift FiniteRegularitySlopeEquation

variable {dim : ℕ}

private theorem weakSolution_of_flux_derivative [NeZero dim] {center : Space dim} {radius : ℝ}
    (coeff : DeGiorgi.EllipticCoeff dim (ball center radius)) {value : Space dim → ℝ}
    {potential : Space dim → Space dim} (regular : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 value point)
    (potentialReg : ContDiffOn ℝ 1 potential (ball center radius)) (direction shift : Space dim) (scale : ℝ)
    (action : ∀ point ∈ ball center radius, DeGiorgi.matMulE (coeff.a point) (gradient value point) =
      shift + scale • (fderiv ℝ potential point direction - fieldDivergence potential point • direction)) :
    DeGiorgi.IsHomogeneousWeakSolution coeff value := by
  let witness := classicalBallWitness regular
  refine ⟨witness.memW1p, ?_⟩
  apply DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn isOpen_ball coeff (fun _ => 0)
    (by intros; simp) (by intros; simp) 0 (by intros; simp) witness
  intro test good
  have testReg : ContDiff ℝ 1 test := good.1.of_le (by simp)
  let residual := fun point => fderiv ℝ potential point direction - fieldDivergence potential point • direction
  have derivativeCont : ContinuousOn (fderiv ℝ potential) (ball center radius) := fun point inside =>
    ((potentialReg.contDiffAt (isOpen_ball.mem_nhds inside)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have divCont : ContinuousOn (fieldDivergence potential) (ball center radius) := by
    unfold fieldDivergence
    exact continuousOn_finsetSum _ fun index _ => (EuclideanSpace.proj index (𝕜 := ℝ)).continuous.comp_continuousOn
      (derivativeCont.clm_apply continuousOn_const)
  have residualCont : ContinuousOn residual (ball center radius) :=
    (derivativeCont.clm_apply continuousOn_const).sub (divCont.smul continuousOn_const)
  have annihilate := derivative_flux_sub_divergence isOpen_ball potentialReg
    (good.1.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)) good.2.1 good.2.2 direction
  change (∫ point in ball center radius, fderiv ℝ test point (residual point)) = 0 at annihilate
  have constZero : (∫ point in ball center radius, fderiv ℝ test point shift) = 0 := by
    rw [fieldDivergence_weak (field := fun _ => shift) isOpen_ball contDiffOn_const testReg good.2.1 good.2.2]
    simp [fieldDivergence]
  change (∫ point in ball center radius,
    inner ℝ (DeGiorgi.matMulE (coeff.a point) (gradient value point)) (DeGiorgi.smoothGradField test point)) = 0
  calc
    _ = ∫ point in ball center radius, fderiv ℝ test point shift + scale * fderiv ℝ test point (residual point) := by
      apply setIntegral_congr_fun measurableSet_ball
      intro point inside
      have same : DeGiorgi.smoothGradField test point = gradient test point := by
        ext index
        exact (gradient_coordinate test point index).symm
      dsimp only
      rw [action point inside, same, real_inner_comm, inner_gradient_left, map_add, map_smul, smul_eq_mul]
    _ = 0 := by
      rw [integral_add (testPair_integrableOn (field := fun _ => shift) continuousOn_const testReg good.2.1 good.2.2)
        ((testPair_integrableOn residualCont testReg good.2.1 good.2.2).const_mul scale),
        integral_const_mul, annihilate, constZero, mul_zero, add_zero]

theorem holder_of_flux_derivative (dimension : 1 < dim) {radius height cap forceBound : ℝ}
    (radiusPos : 0 < radius) (heightNonneg : 0 ≤ height) (capNonneg : 0 ≤ cap) (forceNonneg : 0 ≤ forceBound) :
    ∃ exponent constant : ℝ, 0 < exponent ∧ exponent < 1 ∧ 0 ≤ constant ∧
      ∀ (center : Space dim) (principal : Space dim → Space dim →L[ℝ] Space dim)
        (forcing potential : Space dim → Space dim) (value : Space dim → ℝ) (direction : Space dim) (scale : ℝ),
        (∀ pos ∈ closedBall center radius, ContDiffAt ℝ 1 value pos) →
        ContDiffOn ℝ 1 potential (ball center radius) →
        (∀ vec, ContinuousOn (fun pos => principal pos vec) (ball center radius)) →
        ContinuousOn forcing (ball center radius) →
        (∀ pos ∈ ball center radius, ∀ vec, 2 * ‖vec‖ ^ 2 ≤ inner ℝ vec (principal pos vec)) →
        (∀ pos ∈ ball center radius, ∀ vec, ‖principal pos vec‖ ≤ cap * ‖vec‖) →
        (∀ pos ∈ ball center radius, ‖forcing pos‖ ≤ forceBound) →
        (∀ pos ∈ ball center radius, |value pos| ≤ height) →
        (∀ pos ∈ ball center radius, principal pos (gradient value pos) - forcing pos =
          scale • (fderiv ℝ potential pos direction - fieldDivergence potential pos • direction)) →
        ∀ left ∈ ball center (radius / 2), ∀ right ∈ ball center (radius / 2),
          |value left - value right| ≤ constant * ‖left - right‖ ^ exponent := by
  let limit := 1 + forceBound ^ 2 + cap + forceBound
  have oneLe : 1 ≤ limit := by dsimp [limit]; linarith [sq_nonneg forceBound]
  obtain ⟨exponent, positive, lessOne, constant, nonnegative, estimate⟩ :=
    homogeneous_holder_halfBall (dim := dim + 1) (by omega) (cap := limit ^ 2)
      (sq_pos_of_pos (zero_lt_one.trans_le oneLe)) radiusPos (add_nonneg heightNonneg radiusPos.le)
  refine ⟨exponent, constant, positive, lessOne, nonnegative, ?_⟩
  intro center principal forcing potential value direction scale valueReg potentialReg principalCont forceCont
    elliptic bounded forceBounded valueBounded fluxLaw
  let above := Lift.insert center
  have tailDist (pos : Space (dim + 1)) : dist (tail pos) center ≤ dist pos above := by
    simpa [dist_eq_norm, above] using tail_norm_le (pos - above)
  have headDist (pos : Space (dim + 1)) : |pos 0| ≤ dist pos above := by
    simpa [dist_eq_norm, above] using head_abs_le (pos - above)
  have maps : MapsTo tail (ball above radius) (ball center radius) := fun pos member =>
    (tailDist pos).trans_lt member
  have mapsClosed : MapsTo tail (closedBall above radius) (closedBall center radius) := fun pos member =>
    (tailDist pos).trans member
  let lifted := fun pos : Space (dim + 1) => liftOperator (principal (tail pos)) (forcing (tail pos)) forceBound
  have liftCont (vec : Space (dim + 1)) : ContinuousOn (fun pos => lifted pos vec) (ball above radius) := by
    have baseCont := (principalCont (tail vec)).comp tail.continuous.continuousOn maps
    have rhsCont := forceCont.comp tail.continuous.continuousOn maps
    exact continuousOn_const.add (Lift.insert.continuous.comp_continuousOn (baseCont.sub (rhsCont.const_smul (vec 0))))
  obtain ⟨coeff, scaleEq, action⟩ := exists_normalizedCoeff (operator := lifted) isOpen_ball oneLe
    (fun row column => (EuclideanSpace.proj row (𝕜 := ℝ)).continuous.comp_continuousOn (liftCont (axis column)))
    (fun _ member => liftOperator_coercive (elliptic _ (maps member)) (forceBounded _ (maps member)))
    (fun _ member => liftOperator_bounded (bounded _ (maps member)) capNonneg (forceBounded _ (maps member)))
  have reg (pos) (member : pos ∈ closedBall above radius) : ContDiffAt ℝ 1 (liftValue value) pos :=
    ((valueReg _ (mapsClosed member)).comp pos tail.contDiff.contDiffAt).add head.contDiff.contDiffAt
  let liftedFlux := fun pos : Space (dim + 1) => Lift.insert (potential (tail pos))
  have fluxReg : ContDiffOn ℝ 1 liftedFlux (ball above radius) :=
    Lift.insert.contDiff.comp_contDiffOn (potentialReg.comp tail.contDiff.contDiffOn maps)
  have fluxDiv (pos) (member : pos ∈ ball above radius) :
      fieldDivergence liftedFlux pos = fieldDivergence potential (tail pos) := by
    have same : liftField 0 potential = liftedFlux := by funext loc; simp [liftField, join, liftedFlux]
    rw [← same]
    exact divergence_liftField _ ((potentialReg.contDiffAt (isOpen_ball.mem_nhds (maps member))).differentiableAt one_ne_zero)
  let shift : Space (dim + 1) := (1 + forceBound ^ 2) • axis 0
  have solution := weakSolution_of_flux_derivative coeff.1 reg fluxReg (Lift.insert direction) shift scale (by
    intro pos member
    have baseReg := (potentialReg.contDiffAt (isOpen_ball.mem_nhds (maps member))).differentiableAt one_ne_zero
    have jet : fderiv ℝ liftedFlux pos = _ :=
      (Lift.insert.hasFDerivAt.comp pos (baseReg.hasFDerivAt.comp pos tail.hasFDerivAt)).fderiv
    have drop (vertical : ℝ) (horizontal : Space dim) : tail (join vertical horizontal) = horizontal := by
      ext coordinate; exact join_succ _ _ _
    rw [action pos member, gradient_liftValue ((valueReg _ (ball_subset_closedBall (maps member))).differentiableAt one_ne_zero)]
    change liftOperator _ _ _ _ = _
    rw [liftOperator_apply, join_zero, drop, mul_one, one_smul, fluxLaw _ (maps member), fluxDiv _ member, jet]
    simp only [ContinuousLinearMap.comp_apply, tail_insert, join, map_smul, map_sub, smul_sub, shift])
  have result := estimate above coeff (liftValue value) scaleEq solution
    (fun pos member => (reg pos (ball_subset_closedBall member)).continuousAt.continuousWithinAt)
    (fun pos member => (abs_add_le ..).trans (add_le_add (valueBounded _ (maps member)) ((headDist pos).trans member.le)))
  have embed {pos : Space dim} (member : pos ∈ ball center (radius / 2)) : Lift.insert pos ∈ ball above (radius / 2) := by
    simpa [mem_ball, dist_eq_norm, above, ← map_sub] using member
  intro left leftMem right rightMem
  simpa [liftValue, ← map_sub] using result _ (embed leftMem) _ (embed rightMem)

end Cartan.FiniteRegularitySlopeLift
