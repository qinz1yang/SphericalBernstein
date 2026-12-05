import Cartan.Lib.FrozenGradientSystem
import Cartan.Lib.ScalarSchauderForms

noncomputable section

open Cartan.DivergenceJets InnerProductSpace Set Metric MeasureTheory
open scoped ContDiff Topology NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

namespace Cartan.FrozenGradientSystem

variable {dim : ℕ} {domain : Set (Space dim)}

theorem row_eq_column {jac : Endomorphism dim} (symm : ∀ left right,
    inner ℝ (jac left) right = inner ℝ (jac right) left) (index : Fin dim) :
    row index jac = jac (axis index) := by
  apply ext_inner_right ℝ
  intro vec
  rw [row_inner, symm]
  simp [axis, EuclideanSpace.inner_single_right]

theorem weak_frozen_coordinate (base : Endomorphism dim) {field : Space dim → Space dim}
    (regular : ContDiff ℝ ∞ field) (openDomain : IsOpen domain)
    (symm : ∀ pos ∈ domain, ∀ left right, inner ℝ (fderiv ℝ field pos left) right =
      inner ℝ (fderiv ℝ field pos right) left) (index : Fin dim) (test : Space dim → ℝ)
    (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) :
    (∫ pos in domain, fderiv ℝ test pos (base (row index (fderiv ℝ field pos)))) =
      ∫ pos in domain, tracePair base (fderiv ℝ field pos) * fderiv ℝ test pos (axis index) := by
  let flux := fun pos => base (field pos)
  have fluxReg : ContDiff ℝ ∞ flux := base.contDiff.comp regular
  let differentiated := fun pos => fderiv ℝ flux pos (axis index)
  have colReg : ContDiff ℝ 1 differentiated :=
    ((fluxReg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)
  have coReg : ContDiff ℝ 1 (fun pos => tracePair base (fderiv ℝ field pos)) :=
    (tracePair base).contDiff.comp (regular.fderiv_right (by simp))
  have pointEq (pos : Space dim) : tracePair base (fderiv ℝ field pos) = fieldDivergence flux pos :=
    tracePair_fderiv base (regular.differentiable (by simp) pos)
  calc
    _ = ∫ pos in domain, fderiv ℝ test pos (differentiated pos) := by
      apply setIntegral_congr_fun openDomain.measurableSet
      intro pos mem
      dsimp only
      rw [row_eq_column (symm pos mem)]
      have deriv := (base.hasFDerivAt.comp pos (regular.differentiable (by simp) pos).hasFDerivAt).fderiv
      change _ = fderiv ℝ test pos (fderiv ℝ (base ∘ field) pos (axis index))
      rw [deriv, ContinuousLinearMap.comp_apply]
    _ = -∫ pos in domain, fieldDivergence differentiated pos * test pos :=
      fieldDivergence_weak openDomain colReg.contDiffOn testReg compact inside
    _ = -∫ pos in domain, fderiv ℝ (fun arg => tracePair base (fderiv ℝ field arg)) pos (axis index) * test pos := by
      congr 1
      apply setIntegral_congr_fun openDomain.measurableSet
      intro pos _
      dsimp only
      rw [show (fun arg => tracePair base (fderiv ℝ field arg)) = fieldDivergence flux from funext pointEq,
        fderiv_fieldDivergence (fluxReg.contDiffAt.of_le (by simp))]
    _ = _ := (integralByPartsOn openDomain coReg.contDiffOn testReg compact inside _).symm

theorem weak_gradient_system (base : Endomorphism dim) (coeff : Space dim → Endomorphism dim)
    {field : Space dim → Space dim} (regular : ContDiff ℝ ∞ field) (openDomain : IsOpen domain)
    (symm : ∀ pos ∈ domain, ∀ left right, inner ℝ (fderiv ℝ field pos left) right =
      inner ℝ (fderiv ℝ field pos right) left) (coeffCont : ContinuousOn coeff domain)
    (test : Space dim → Space dim) (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test)
    (inside : tsupport test ⊆ domain) :
    (∫ pos in domain, principal base (coeff pos) (fderiv ℝ field pos) (fderiv ℝ test pos)) =
      ∫ pos in domain, tracePair (coeff pos) (fderiv ℝ field pos) *
        tracePair (ContinuousLinearMap.id ℝ _) (fderiv ℝ test pos) := by
  let probe := fun (index : Fin dim) (pos : Space dim) => test pos index
  have probeReg (index) : ContDiff ℝ 1 (probe index) := (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.comp testReg
  have probeCompact (index) : HasCompactSupport (probe index) := compact.comp_left (g := EuclideanSpace.proj index (𝕜 := ℝ)) (map_zero _)
  have probeInside (index) : tsupport (probe index) ⊆ domain :=
    (tsupport_comp_subset (g := EuclideanSpace.proj index (𝕜 := ℝ)) (map_zero _) _).trans inside
  have eval (index pos vec) : fderiv ℝ (probe index) pos vec = (fderiv ℝ test pos vec) index :=
    congrArg (fun form : Space dim →L[ℝ] ℝ => form vec)
      ((EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp pos (testReg.differentiable one_ne_zero pos).hasFDerivAt).fderiv
  let lhs := fun index pos => fderiv ℝ (probe index) pos (base (row index (fderiv ℝ field pos)))
  let factor := fun (matrix : Space dim → Endomorphism dim) pos => tracePair (matrix pos) (fderiv ℝ field pos)
  let rhs := fun (matrix : Space dim → Endomorphism dim) (index : Fin dim) pos =>
    factor matrix pos * fderiv ℝ (probe index) pos (axis index)
  have jacCont := regular.continuous_fderiv (by simp)
  have lint (index) : IntegrableOn (lhs index) domain := by
    exact testPair_integrableOn (base.continuous.comp ((row index).continuous.comp jacCont)).continuousOn
      (probeReg index) (probeCompact index) (probeInside index)
  have rint (matrix : Space dim → Endomorphism dim) (cont : ContinuousOn matrix domain) (index) :
      IntegrableOn (rhs matrix index) domain := by
    apply Integrable.integrableOn
    apply integrable_mul_local_test (domain := domain)
    · simpa [factor, ← traceMap_apply] using (((traceMap (dim := dim)).continuous.comp_continuousOn cont).clm_apply jacCont.continuousOn)
    · exact ((probeReg index).continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact (probeCompact index).fderiv_apply (𝕜 := ℝ) _
    · exact (tsupport_fderiv_apply_subset ℝ _).trans (probeInside index)
  let fixed := fun _ : Space dim => base
  have columnEq (index) : (∫ pos in domain, lhs index pos) = ∫ pos in domain, rhs fixed index pos :=
    weak_frozen_coordinate base regular openDomain symm index (probe index) (probeReg index) (probeCompact index) (probeInside index)
  have fluxEval (matrix : Space dim → Endomorphism dim) (pos) :
      factor matrix pos * tracePair (ContinuousLinearMap.id ℝ _) (fderiv ℝ test pos) =
        ∑ index, rhs matrix index pos := by simp [rhs, tracePair_apply, eval, Finset.mul_sum]
  have lhsEval (pos) : principal base (coeff pos) (fderiv ℝ field pos) (fderiv ℝ test pos) =
      (∑ index, lhs index pos) + ((∑ index, rhs coeff index pos) - ∑ index, rhs fixed index pos) := by
    simp only [principal_apply, ← fluxEval, factor, fixed, sub_mul, lhs, eval]
    congr 1
    exact Finset.sum_congr rfl fun index _ => (real_inner_comm ..).trans (row_inner ..)
  simp_rw [lhsEval]
  change _ = ∫ pos in domain, factor coeff pos * _
  simp_rw [fluxEval]
  have leftInt := integrable_finsetSum Finset.univ fun index _ => lint index
  have sourceInt := integrable_finsetSum Finset.univ fun index _ => rint coeff coeffCont index
  have fixedInt := integrable_finsetSum Finset.univ fun index _ => rint fixed continuousOn_const index
  rw [integral_add, integral_sub, integral_finsetSum _ (fun index _ => lint index),
    integral_finsetSum _ (fun index _ => rint fixed continuousOn_const index)]
  · simp only [columnEq]; ring
  · exact sourceInt
  · exact fixedInt
  · exact leftInt
  · exact sourceInt.sub fixedInt

end Cartan.FrozenGradientSystem
