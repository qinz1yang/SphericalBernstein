import Cartan.Spec.cartan_binding_transition_density_bounds
import Cartan.Proof.cartan_binding_transition_density_bounds.Radial
import Cartan.Proof.cartan_binding_transition_density_bounds.Coordinates

noncomputable section

open Filter Topology

namespace Cartan.Proof

open Folded FoldedBindingCollar BindingTransition

theorem cartan_binding_transition_density_bounds : Cartan.Spec.cartan_binding_transition_density_bounds := by
  intro dim param sectionMap error paramPos metric jet tolerance tolPos
  obtain ⟨metricWidth, metricWidthPos, metricBound, metricPos, metricEstimate⟩ := metric
  obtain ⟨jetWidth, jetWidthPos, bound, boundPos, jetEstimate⟩ := jet
  let multiplier := 2 * (DeGiorgi.Mst : ℝ)
  have multNonneg : 0 ≤ multiplier := by dsimp [multiplier]; positivity
  obtain ⟨scale, scalePos, metricSmall, jetSmall, valueSmall, quadSmall⟩ :=
    selectScale metricWidthPos jetWidthPos tolPos bound (1 + multiplier) metricBound
  refine ⟨scale, scalePos, ?_⟩
  intro axis unitAxis logq label height labelMem heightBound
  let coord : Coords 6 := ![logq, label, height, 0, 0, 0]
  let cutoff := profile param scale
  let field := fun point : Coords 6 => cutoff (point 0) * error axis point
  let gradient := coordinateDeriv field coord
  let inverse := (tubeMetric (sectionSlice sectionMap) param coord)⁻¹
  change cutoff logq * error axis ![logq, label, 0, 0, 0, 0] = 0 ∧
    |cutoff logq * error axis coord| < tolerance ∧ quadratic inverse gradient < tolerance ^ 2
  by_cases inside : radiusAt param logq ≤ 2 * scale
  · obtain ⟨center, fieldDiff, valueBound, partialBound, inactive⟩ :=
      jetEstimate axis unitAxis logq label height labelMem heightBound (inside.trans_lt jetSmall)
    obtain ⟨cutoffDiff, cutoffSlope⟩ := profileJet paramPos scalePos inside
    let peak := bound * (2 * scale)
    let gradPeak := (1 + multiplier) * peak
    have peakNonneg : 0 ≤ peak := by dsimp [peak]; positivity
    have gradNonneg : 0 ≤ gradPeak := by dsimp [gradPeak]; positivity
    have jetLe : bound * radiusAt param logq ≤ peak := mul_le_mul_of_nonneg_left inside boundPos.le
    have valueLe : |error axis coord| ≤ peak := valueBound.trans jetLe
    have cutoffLe : |cutoff logq| ≤ 1 := by
      rw [show cutoff logq = Real.smoothTransition (2 - radiusAt param logq / scale) from rfl,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    refine ⟨by rw [center, mul_zero], ?_, ?_⟩
    · rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) cutoffLe) (valueLe.trans_lt valueSmall)
    · have formula (index : Fin 6) : gradient index =
          (if index = 0 then deriv cutoff logq else 0) * error axis coord +
            cutoff logq * coordinateDeriv (error axis) coord index :=
        coordinateProduct cutoff (error axis) coord cutoffDiff fieldDiff index
      have gradientBound (index : Fin 6) : |gradient index| ≤ gradPeak := by
        have partLe : |coordinateDeriv (error axis) coord index| ≤ peak := (partialBound index).trans jetLe
        have slopeLe : |if index = 0 then deriv cutoff logq else 0| ≤ multiplier := by
          split
          · exact cutoffSlope
          · simpa using multNonneg
        rw [formula]
        calc
          _ ≤ _ := abs_add_le _ _
          _ ≤ multiplier * peak + 1 * peak := by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul slopeLe valueLe (abs_nonneg _) multNonneg)
              (mul_le_mul cutoffLe partLe (abs_nonneg _) zero_le_one)
          _ = gradPeak := by dsimp [gradPeak]; ring
      have orbitZero (index : Fin 6) (orbit : 3 ≤ index.val) : gradient index = 0 := by
        have indexNe : index ≠ 0 := by rintro rfl; norm_num at orbit
        rw [formula, ite_eq_right indexNe, inactive index orbit, zero_mul, mul_zero, add_zero]
      have slots : gradient = ![gradient 0, gradient 1, gradient 2, 0, 0, 0] := by
        funext index
        fin_cases index <;> first | rfl | exact orbitZero _ (by decide)
      have squareBound (index : Fin 6) : gradient index ^ 2 ≤ gradPeak ^ 2 :=
        sq_le_sq.mpr ((gradientBound index).trans_eq (abs_of_nonneg gradNonneg).symm)
      calc
        quadratic inverse gradient = quadratic inverse ![gradient 0, gradient 1, gradient 2, 0, 0, 0] :=
          congrArg (quadratic inverse) slots
        _ ≤ metricBound * (gradient 0 ^ 2 + gradient 1 ^ 2 + gradient 2 ^ 2) :=
          metricEstimate logq label height labelMem heightBound (inside.trans_lt metricSmall) _ _ _
        _ ≤ metricBound * (gradPeak ^ 2 + gradPeak ^ 2 + gradPeak ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (squareBound 0) (squareBound 1))
            (squareBound 2)) metricPos.le
        _ = metricBound * (3 * gradPeak ^ 2) := by ring
        _ < tolerance ^ 2 := quadSmall
  · have outside := lt_of_not_ge inside
    have zeroAt {arg : ℝ} (large : 2 * scale < radiusAt param arg) : cutoff arg = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ scalePos).2 large.le))
    obtain ⟨slope, radiusDeriv, _⟩ := radiusDerivative paramPos logq
    have continuous : ContinuousAt (fun point : Coords 6 => radiusAt param (point 0)) coord :=
      ContinuousAt.comp (f := fun point : Coords 6 => point 0) (g := radiusAt param)
        radiusDeriv.continuousAt (continuous_apply (0 : Fin 6)).continuousAt
    have largeNear : ∀ᶠ point in 𝓝 coord, 2 * scale < radiusAt param (point 0) :=
      continuousAt_const.eventually_lt continuous outside
    have germ : field =ᶠ[𝓝 coord] fun _ => 0 := by
      filter_upwards [largeNear] with point large
      exact mul_eq_zero.mpr (Or.inl (zeroAt large))
    have gradientZero : gradient = 0 := coordinateZeroOfGerm field coord germ
    rw [zeroAt outside, zero_mul, zero_mul, abs_zero, gradientZero]
    simpa [quadratic, tolPos] using sq_pos_of_pos tolPos

end Cartan.Proof
