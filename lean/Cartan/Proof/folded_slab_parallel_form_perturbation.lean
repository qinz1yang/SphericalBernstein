import Cartan.Spec.folded_slab_parallel_form_perturbation
import Cartan.Lib.FoldedHessianStretchJets
import Cartan.Lib.ParallelFiberScalars

namespace Cartan.Proof

open FoldedSlabDistanceFrame

private theorem weightedSquare {coefficient bound : ℝ} (small : |coefficient| ≤ bound)
    (value : ℝ) : |coefficient * value ^ 2| ≤ bound * value ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg value)]
  exact mul_le_mul_of_nonneg_right small (sq_nonneg value)

private theorem perturbedBlock {acceleration gradient curvature fittedAcceleration fittedGradient
    fittedCurvature : ℝ} (center : centerBlockBound fittedAcceleration fittedGradient fittedCurvature 12)
    (timeError : |acceleration - fittedAcceleration| ≤ 1 / 500)
    (mixedError : |gradient - fittedGradient| ≤ 1 / 500)
    (angularError : |curvature - fittedCurvature| ≤ 1 / 500) :
    centerBlockBound acceleration gradient curvature (1201 / 100) := by
  intro time meridian
  have cross : |2 * (gradient - fittedGradient) * time * meridian| ≤
      (1 / 500) * (time ^ 2 + meridian ^ 2) := by
    calc
      _ = (2 * |time| * |meridian|) * |gradient - fittedGradient| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ (2 * |time| * |meridian|) * (1 / 500) :=
        mul_le_mul_of_nonneg_left mixedError (by positivity)
      _ ≤ _ := by
        have young := sq_nonneg (|time| - |meridian|)
        rw [sub_sq, sq_abs, sq_abs] at young
        linarith only [young]
  obtain ⟨centerLower, centerUpper⟩ := abs_le.mp (center time meridian)
  obtain ⟨timeLower, timeUpper⟩ := abs_le.mp (weightedSquare timeError time)
  obtain ⟨mixedLower, mixedUpper⟩ := abs_le.mp cross
  obtain ⟨angularLower, angularUpper⟩ := abs_le.mp (weightedSquare angularError meridian)
  apply abs_le.mpr
  constructor <;> linarith only [centerLower, centerUpper, timeLower, timeUpper,
    mixedLower, mixedUpper, angularLower, angularUpper, sq_nonneg time, sq_nonneg meridian]

private theorem fullForm {acceleration gradient : ℝ} {bent : Fin 4 → ℝ}
    (block : centerBlockBound acceleration gradient (bent 0) (1201 / 100))
    (diagonal : ∀ index, |bent index| ≤ 1201 / 100) (time : ℝ) (angular : Coords 4) :
    |acceleration * time ^ 2 - 2 * gradient * time * angular 0 -
      ∑ index, bent index * angular index ^ 2| ≤ (1201 / 100) * (time ^ 2 + ∑ index, angular index ^ 2) := by
  have tail : |∑ index : Fin 3, bent index.succ * angular index.succ ^ 2| ≤
      (1201 / 100) * ∑ index : Fin 3, angular index.succ ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun index _ =>
      weightedSquare (diagonal index.succ) (angular index.succ))
  rw [Fin.sum_univ_succ (fun index => bent index * angular index ^ 2),
    Fin.sum_univ_succ (fun index => angular index ^ 2), ← sub_sub]
  exact (abs_sub _ _).trans ((add_le_add (block time (angular 0)) tail).trans_eq (by ring))

theorem folded_slab_parallel_form_perturbation : Cartan.Spec.folded_slab_parallel_form_perturbation := by
  intro actual acceleration fittedAcceleration fittedGradient fittedCurvature offset budget center
    accelerationClose gradientClose curvatureClose offsetSmall
  let stretch := PhysicalDistanceMassForms.parallelFactor actual.curv offset
  let bent (index : Fin 4) := (Real.sin offset + actual.curv index * Real.cos offset) / stretch index
  have stretchBounds (index : Fin 4) : 999999 / 1000000 ≤ stretch index ∧
      stretch index ≤ 1000001 / 1000000 := by
    obtain ⟨lower, upper, _⟩ := FoldedHessianStretchJets.factor_bounds budget offsetSmall index
    exact ⟨lower, (le_abs_self _).trans upper⟩
  have stretchPos (index : Fin 4) : 0 < stretch index :=
    lt_of_lt_of_le (by norm_num) (stretchBounds index).1
  have sinRatio (index : Fin 4) : |Real.sin offset / stretch index| ≤ 1 / 1000000 := by
    rw [abs_div, abs_of_pos (stretchPos index), div_le_iff₀ (stretchPos index)]
    linarith only [Real.abs_sin_le_abs.trans offsetSmall, (stretchBounds index).1]
  have bendChange (index : Fin 4) : |bent index - actual.curv index| ≤ 1 / 1000 := by
    have shift := ParallelFiber.rate_shift actual.curv (height := offset) (idx := index)
      (ne_of_gt (stretchPos index))
    have rateEq : ParallelFiber.rate actual.curv offset index = -bent index := by
      change (-Real.sin offset - actual.curv index * Real.cos offset) / stretch index =
        -((Real.sin offset + actual.curv index * Real.cos offset) / stretch index)
      ring
    rw [rateEq] at shift
    change -bent index + actual.curv index =
      -(Real.sin offset / stretch index) * (1 + actual.curv index ^ 2) at shift
    have identity : bent index - actual.curv index =
        Real.sin offset / stretch index * (1 + actual.curv index ^ 2) := by linarith only [shift]
    have squareBound := pow_le_pow_left₀ (abs_nonneg _) (FoldedHessianStretchJets.curvature_bound budget index) 2
    rw [sq_abs] at squareBound
    have nonnegative : 0 ≤ 1 + actual.curv index ^ 2 := by positivity
    rw [identity, abs_mul, abs_of_nonneg nonnegative]
    exact (mul_le_mul_of_nonneg_right (sinRatio index) nonnegative).trans (by linarith only [squareBound])
  have reciprocal : |1 / stretch 0 - 1| ≤ 1 / 10000 := by
    apply abs_le.mpr
    constructor
    · have lower : 1 - 1 / 10000 ≤ 1 / stretch 0 := by
        rw [le_div_iff₀ (stretchPos 0)]
        linarith only [(stretchBounds 0).2]
      linarith only [lower]
    · have upper : 1 / stretch 0 ≤ 1 + 1 / 10000 := by
        rw [div_le_iff₀ (stretchPos 0)]
        linarith only [(stretchBounds 0).1]
      linarith only [upper]
  have combine {value base fitted : ℝ} (changeBound : |value - base| ≤ 1 / 1000)
      (fitBound : |base - fitted| ≤ 1 / 1000) : |value - fitted| ≤ 1 / 500 :=
    (abs_sub_le value base fitted).trans (by linarith only [changeBound, fitBound])
  apply fullForm (acceleration := acceleration - Real.sin offset / stretch 0 * actual.gradient ^ 2)
    (gradient := actual.gradient / stretch 0) (bent := bent)
  · apply perturbedBlock center
    · apply combine _ accelerationClose
      rw [show acceleration - Real.sin offset / stretch 0 * actual.gradient ^ 2 - acceleration =
        -(Real.sin offset / stretch 0 * actual.gradient ^ 2) by ring, abs_neg]
      have squareBound := pow_le_pow_left₀ (abs_nonneg _) budget.2.2 2
      rw [sq_abs] at squareBound
      exact (weightedSquare (sinRatio 0) actual.gradient).trans (by linarith only [squareBound])
    · apply combine _ gradientClose
      rw [show actual.gradient / stretch 0 - actual.gradient =
        actual.gradient * (1 / stretch 0 - 1) by ring, abs_mul]
      exact (mul_le_mul budget.2.2 reciprocal (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · exact combine (bendChange 0) curvatureClose
  · intro index
    calc
      |bent index| = |(bent index - actual.curv index) + actual.curv index| := by rw [sub_add_cancel]
      _ ≤ |bent index - actual.curv index| + |actual.curv index| := abs_add_le ..
      _ ≤ 1201 / 100 := by linarith only [bendChange index, FoldedHessianStretchJets.curvature_bound budget index]

end Cartan.Proof
