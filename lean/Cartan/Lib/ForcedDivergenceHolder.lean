import Cartan.Lib.ClassicalDivergenceHolder
import Cartan.Lib.ForcedDivergenceLift

noncomputable section

open Metric Set InnerProductSpace
open scoped Topology ContDiff

namespace Cartan.DivergenceJets

open Lift

variable {dim : ℕ}

theorem forced_holder_halfBall (dimension : 1 < dim) {radius height cap forceBound : ℝ}
    (radiusPos : 0 < radius) (heightNonneg : 0 ≤ height) (capNonneg : 0 ≤ cap)
    (forceNonneg : 0 ≤ forceBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ exponent < 1 ∧ ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (center : Space dim) (principal : Space dim → Space dim →L[ℝ] Space dim)
        (forcing : Space dim → Space dim) (value : Space dim → ℝ),
        (∀ pos ∈ closedBall center radius, ContDiffAt ℝ 1 value pos) →
        (∀ vec, ContinuousOn (fun pos => principal pos vec) (ball center radius)) →
        ContinuousOn forcing (ball center radius) →
        (∀ pos ∈ ball center radius, ∀ vec, 2 * ‖vec‖ ^ 2 ≤ inner ℝ vec (principal pos vec)) →
        (∀ pos ∈ ball center radius, ∀ vec, ‖principal pos vec‖ ≤ cap * ‖vec‖) →
        (∀ pos ∈ ball center radius, ‖forcing pos‖ ≤ forceBound) →
        (∀ pos ∈ ball center radius, |value pos| ≤ height) →
        ContDiffOn ℝ 1 (fun pos => principal pos (gradient value pos) - forcing pos) (ball center radius) →
        (∀ pos ∈ ball center radius, fieldDivergence (fun loc => principal loc (gradient value loc) - forcing loc) pos = 0) →
        ∀ left ∈ ball center (radius / 2), ∀ right ∈ ball center (radius / 2),
          |value left - value right| ≤ constant * ‖left - right‖ ^ exponent := by
  let limit := 1 + forceBound ^ 2 + cap + forceBound
  have limitOne : 1 ≤ limit := by dsimp [limit]; linarith [sq_nonneg forceBound]
  obtain ⟨exponent, expPos, expLt, constant, constNonneg, holder⟩ :=
    homogeneous_holder_halfBall (dim := dim + 1) (by omega) (cap := limit ^ 2)
      (sq_pos_of_pos (zero_lt_one.trans_le limitOne)) radiusPos (add_nonneg heightNonneg radiusPos.le)
  refine ⟨exponent, expPos, expLt, constant, constNonneg, ?_⟩
  intro center principal forcing value valueReg principalCont forceCont coercive bounded forces values fieldReg fieldEq
  let above := insert center
  have tailDist (pos : Space (dim + 1)) : dist (tail pos) center ≤ dist pos above := by
    simpa [dist_eq_norm, above] using tail_norm_le (pos - above)
  have headDist (pos : Space (dim + 1)) : |pos 0| ≤ dist pos above := by
    simpa [dist_eq_norm, above] using head_abs_le (pos - above)
  have openMap : MapsTo tail (ball above radius) (ball center radius) := fun pos member =>
    (tailDist pos).trans_lt member
  have closedMap : MapsTo tail (closedBall above radius) (closedBall center radius) := fun pos member =>
    (tailDist pos).trans member
  let lifted := fun pos : Space (dim + 1) => liftOperator (principal (tail pos)) (forcing (tail pos)) forceBound
  have liftCont (vec : Space (dim + 1)) : ContinuousOn (fun pos => lifted pos vec) (ball above radius) := by
    have baseCont := (principalCont (tail vec)).comp tail.continuous.continuousOn openMap
    have rhsCont := forceCont.comp tail.continuous.continuousOn openMap
    have result := insert.continuous.comp_continuousOn (baseCont.sub (rhsCont.const_smul (vec 0)))
    exact continuousOn_const.add result
  obtain ⟨coeff, coeffLimit, coeffAction⟩ := exists_normalizedCoeff (dim := dim + 1) (domain := ball above radius)
    isOpen_ball (operator := lifted) limitOne
    (fun row column => (EuclideanSpace.proj row (𝕜 := ℝ)).continuous.comp_continuousOn (liftCont (axis column)))
    (fun _ member => liftOperator_coercive (coercive _ (openMap member)) (forces _ (openMap member)))
    (fun _ member => liftOperator_bounded (bounded _ (openMap member)) capNonneg (forces _ (openMap member)))
  let baseField := fun pos => principal pos (gradient value pos) - forcing pos
  let field := liftField (1 + forceBound ^ 2) baseField
  have reg (pos) (member : pos ∈ closedBall above radius) : ContDiffAt ℝ 1 (liftValue value) pos :=
    ((valueReg _ (closedMap member)).comp pos tail.contDiff.contDiffAt).add head.contDiff.contDiffAt
  have fieldRegular : ContDiffOn ℝ 1 field (ball above radius) := by
    have hor := insert.contDiff.comp_contDiffOn (fieldReg.comp tail.contDiff.contDiffOn openMap)
    exact contDiffOn_const.add hor
  have action (pos) (member : pos ∈ ball above radius) :
      DeGiorgi.matMulE (coeff.1.a pos) (gradient (liftValue value) pos) = field pos := by
    rw [coeffAction pos member, gradient_liftValue ((valueReg _ (ball_subset_closedBall (openMap member))).differentiableAt one_ne_zero)]
    unfold lifted field liftField baseField
    rw [liftOperator_apply]
    have drop : ∀ vertical (horizontal : Space dim), tail (join vertical horizontal) = horizontal := by
      intro vertical horizontal
      ext index; exact join_succ _ _ _
    rw [join_zero, drop, mul_one, one_smul]
  have equation (pos) (member : pos ∈ ball above radius) : fieldDivergence field pos = 0 :=
    (divergence_liftField _ ((fieldReg.contDiffAt (isOpen_ball.mem_nhds (openMap member))).differentiableAt one_ne_zero)).trans
      (fieldEq _ (openMap member))
  have liftedEstimate := holder above coeff (liftValue value) coeffLimit
    (classical_isHomogeneousWeakSolution coeff.1 reg fieldRegular action equation)
    (fun pos member => (reg pos (ball_subset_closedBall member)).continuousAt.continuousWithinAt)
    (fun pos member => (abs_add_le ..).trans (add_le_add (values _ (openMap member)) ((headDist pos).trans member.le)))
  have embedded {pos : Space dim} (member : pos ∈ ball center (radius / 2)) : insert pos ∈ ball above (radius / 2) := by
    rw [mem_ball, dist_eq_norm] at member ⊢
    simpa [above, ← map_sub] using member
  intro left leftMem right rightMem
  simpa [liftValue, ← map_sub] using liftedEstimate _ (embedded leftMem) _ (embedded rightMem)

end Cartan.DivergenceJets
