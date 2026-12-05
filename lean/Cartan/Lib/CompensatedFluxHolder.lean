import Cartan.Lib.JetBoxDirectionalData
import Cartan.Lib.WeakDirectionalFlux
import Cartan.Lib.ForcedDivergenceHolder

noncomputable section

open Metric Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.CompensatedFluxHolder

open DivergenceJets DivergenceJets.Lift JetBoxDirectionalData

theorem interior_estimate {dim : ℕ} (dimension : 1 < dim) {radius height cap forceBound : ℝ}
    (radiusPos : 0 < radius) (heightNonneg : 0 ≤ height) (capNonneg : 0 ≤ cap)
    (forceNonneg : 0 ≤ forceBound) :
    ∃ exponent constant : ℝ, 0 < exponent ∧ exponent < 1 ∧ 0 ≤ constant ∧
      ∀ (center : Space dim) (value : Space dim → ℝ) (principal : Space dim → Space dim →L[ℝ] Space dim)
        (forcing field : Space dim → Space dim) (direction : Space dim),
        BallField center radius height cap forceBound value principal forcing field direction →
        ∀ left ∈ ball center (radius / 2), ∀ right ∈ ball center (radius / 2),
          |value left - value right| ≤ constant * ‖left - right‖ ^ exponent := by
  let limit := 1 + forceBound ^ 2 + cap + forceBound
  have limitOne : 1 ≤ limit := by dsimp [limit]; linarith [sq_nonneg forceBound]
  obtain ⟨exponent, expPos, expLt, constant, constNonneg, holder⟩ :=
    homogeneous_holder_halfBall (dim := dim + 1) (by omega) (cap := limit ^ 2)
      (sq_pos_of_pos (zero_lt_one.trans_le limitOne)) radiusPos (add_nonneg heightNonneg radiusPos.le)
  refine ⟨exponent, constant, expPos, expLt, constNonneg, ?_⟩
  intro center value principal forcing field direction data
  let above := Lift.insert center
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
    have baseCont := (data.principalCont (tail vec)).comp tail.continuous.continuousOn openMap
    have rhsCont := data.forceCont.comp tail.continuous.continuousOn openMap
    exact continuousOn_const.add (Lift.insert.continuous.comp_continuousOn (baseCont.sub (rhsCont.const_smul (vec 0))))
  obtain ⟨coeff, coeffLimit, coeffAction⟩ := exists_normalizedCoeff (dim := dim + 1) (domain := ball above radius)
    isOpen_ball (operator := lifted) limitOne
    (fun row column => (EuclideanSpace.proj row (𝕜 := ℝ)).continuous.comp_continuousOn (liftCont (axis column)))
    (fun _ member => liftOperator_coercive (data.coercive _ (openMap member)) (data.forceSize _ (openMap member)))
    (fun _ member => liftOperator_bounded (data.opBound _ (openMap member)) capNonneg (data.forceSize _ (openMap member)))
  let liftedField := fun pos : Space (dim + 1) => Lift.insert (field (tail pos))
  have fieldReg : ContDiffOn ℝ 1 liftedField (ball above radius) :=
    Lift.insert.contDiff.comp_contDiffOn (data.fieldReg.comp tail.contDiff.contDiffOn openMap)
  have reg (pos) (member : pos ∈ closedBall above radius) : ContDiffAt ℝ 1 (liftValue value) pos :=
    ((data.regular _ (closedMap member)).comp pos tail.contDiff.contDiffAt).add head.contDiff.contDiffAt
  let offset := (1 + forceBound ^ 2) • (axis 0 : Space (dim + 1))
  have action (pos) (member : pos ∈ ball above radius) :
      DeGiorgi.matMulE (coeff.1.a pos) (gradient (liftValue value) pos) =
        offset + (fderiv ℝ liftedField pos (Lift.insert direction) - fieldDivergence liftedField pos • Lift.insert direction) := by
    have fieldDiff := (data.fieldReg.contDiffAt (isOpen_ball.mem_nhds (openMap member))).differentiableAt one_ne_zero
    have fieldDeriv : fderiv ℝ liftedField pos = _ :=
      (Lift.insert.hasFDerivAt.comp pos (fieldDiff.hasFDerivAt.comp pos tail.hasFDerivAt)).fderiv
    have fieldDiv : fieldDivergence liftedField pos = fieldDivergence field (tail pos) := by
      have equal : liftField 0 field = liftedField := by
        funext loc
        simp [liftField, join, liftedField]
      rw [← equal]
      exact divergence_liftField 0 fieldDiff
    have drop (horizontal : Space dim) : tail (join 1 horizontal) = horizontal := by
      ext index; exact join_succ ..
    rw [coeffAction pos member, gradient_liftValue ((data.regular _ (ball_subset_closedBall (openMap member))).differentiableAt one_ne_zero)]
    simp only [lifted, liftOperator_apply, drop, join_zero, mul_one, one_smul, data.fieldAction _ (openMap member)]
    simp only [join, map_sub, map_smul, fieldDiv, fieldDeriv, ContinuousLinearMap.comp_apply, tail_insert, offset]
  have estimate := holder above coeff (liftValue value) coeffLimit
    (WeakDirectionalFlux.homogeneous_of_compensated_flux coeff.1 reg liftedField fieldReg offset (Lift.insert direction) action)
    (fun pos member => (reg pos (ball_subset_closedBall member)).continuousAt.continuousWithinAt)
    (fun pos member => (abs_add_le ..).trans (add_le_add (data.valueSize _ (openMap member)) ((headDist pos).trans member.le)))
  have embedded {pos : Space dim} (member : pos ∈ ball center (radius / 2)) : Lift.insert pos ∈ ball above (radius / 2) := by
    rw [mem_ball, dist_eq_norm] at member ⊢
    simpa [above, ← map_sub] using member
  intro left leftMem right rightMem
  simpa [liftValue, ← map_sub] using estimate _ (embedded leftMem) _ (embedded rightMem)

end Cartan.CompensatedFluxHolder
