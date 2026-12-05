import Cartan.Lib.PhysicalJetDivergenceEquation

noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)}

theorem integrable_mul_local_test {coeff test : Space dim → ℝ}
    (coeffCont : ContinuousOn coeff domain) (testCont : Continuous test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) :
    Integrable (fun pos => coeff pos * test pos) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport test)
  · exact ContinuousOn.integrableOn_compact compact ((coeffCont.mono inside).mul testCont.continuousOn)
  · intro pos outside
    simp [image_eq_zero_of_notMem_tsupport outside]

theorem integralByPartsOn {coeff test : Space dim → ℝ} (openDomain : IsOpen domain)
    (coeffReg : ContDiffOn ℝ 1 coeff domain) (testReg : ContDiff ℝ 1 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) (direction : Space dim) :
    (∫ pos in domain, coeff pos * fderiv ℝ test pos direction) =
      -∫ pos in domain, fderiv ℝ coeff pos direction * test pos := by
  have testDeriv := compact.fderiv_apply (𝕜 := ℝ) direction
  have derivInside := (tsupport_fderiv_apply_subset ℝ direction).trans inside
  have derivCont := (testReg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := direction))
  have coeffDeriv : ContinuousOn (fun pos => fderiv ℝ coeff pos direction) domain := by
    intro pos member
    exact (((coeffReg.contDiffAt (openDomain.mem_nhds member)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have testZero {pos} (outside : pos ∉ domain) : test pos = 0 :=
    image_eq_zero_of_notMem_tsupport (fun member => outside (inside member))
  have derivZero {pos} (outside : pos ∉ domain) : fderiv ℝ test pos direction = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun loc => fderiv ℝ test loc direction)
      (fun member => outside (derivInside member))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun pos outside => by
    rw [derivZero outside, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun pos outside => by
      rw [testZero outside, mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_local_test coeffDeriv testReg.continuous compact inside)
    (integrable_mul_local_test coeffReg.continuousOn derivCont testDeriv derivInside)
    (integrable_mul_local_test coeffReg.continuousOn testReg.continuous compact inside)
    (fun pos member => (coeffReg.contDiffAt (openDomain.mem_nhds (inside member))).differentiableAt one_ne_zero)
    (fun pos _ => testReg.differentiable one_ne_zero pos)

theorem eval_eq_sum_axis (form : Space dim →L[ℝ] ℝ) (vector : Space dim) :
    form vector = ∑ index, vector index * form (axis index) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin dim) ℝ).sum_repr vector]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, axis]

theorem fieldDivergence_weak {field : Space dim → Space dim} {test : Space dim → ℝ}
    (openDomain : IsOpen domain) (fieldReg : ContDiffOn ℝ 1 field domain)
    (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) :
    (∫ pos in domain, fderiv ℝ test pos (field pos)) =
      -∫ pos in domain, fieldDivergence field pos * test pos := by
  have coordReg (index : Fin dim) : ContDiffOn ℝ 1 (fun pos => field pos index) domain :=
    (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.comp_contDiffOn fieldReg
  have coordDeriv (pos) (member : pos ∈ domain) (index : Fin dim) :
      (fderiv ℝ field pos (axis index)) index = fderiv ℝ (fun loc => field loc index) pos (axis index) :=
    (congrArg (fun deriv : Space dim →L[ℝ] ℝ => deriv (axis index))
      (((EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp pos
        ((fieldReg.contDiffAt (openDomain.mem_nhds member)).differentiableAt one_ne_zero).hasFDerivAt).fderiv)).symm
  have leftInt (index : Fin dim) : IntegrableOn
      (fun pos => field pos index * fderiv ℝ test pos (axis index)) domain :=
    (integrable_mul_local_test (coordReg index).continuousOn
      ((testReg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (compact.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans inside)).integrableOn
  have rightInt (index : Fin dim) : IntegrableOn
      (fun pos => fderiv ℝ (fun loc => field loc index) pos (axis index) * test pos) domain := by
    apply Integrable.integrableOn
    apply integrable_mul_local_test _ testReg.continuous compact inside
    intro pos member
    exact ((((coordReg index).contDiffAt (openDomain.mem_nhds member)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  calc
    _ = ∫ pos in domain, ∑ index, field pos index * fderiv ℝ test pos (axis index) := by
      exact setIntegral_congr_fun openDomain.measurableSet (fun _ _ => eval_eq_sum_axis _ _)
    _ = ∑ index, ∫ pos in domain, field pos index * fderiv ℝ test pos (axis index) :=
      integral_finsetSum _ (fun index _ => leftInt index)
    _ = ∑ index, -(∫ pos in domain, fderiv ℝ (fun loc => field loc index) pos (axis index) * test pos) := by
      exact Finset.sum_congr rfl (fun index _ => integralByPartsOn openDomain (coordReg index)
        testReg compact inside (axis index))
    _ = -∫ pos in domain, ∑ index, fderiv ℝ (fun loc => field loc index) pos (axis index) * test pos := by
      rw [Finset.sum_neg_distrib, integral_finsetSum _ (fun index _ => rightInt index)]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun openDomain.measurableSet
      intro pos member
      simp only [fieldDivergence, Finset.sum_mul, coordDeriv pos member]

theorem ControlledEquation.linearizedField_weak {flux : Jet dim → Space dim} {source : Jet dim → ℝ}
    {graph test : Space dim → ℝ} {firstBound buffer lower upper : ℝ} {bounds : ℕ → ℝ}
    (control : ControlledEquation domain firstBound buffer lower upper bounds flux source graph)
    (openDomain : IsOpen domain) (margin : 0 < buffer) (index : Fin dim)
    (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) :
    (∫ pos in domain, fderiv ℝ test pos (linearizedField flux source graph (axis index) pos)) = 0 := by
  rw [fieldDivergence_weak openDomain (control.linearizedField_contDiffOn openDomain margin _)
    testReg compact inside]
  have zeroIntegral := setIntegral_congr_fun (μ := volume) openDomain.measurableSet
    (f := fun pos => fieldDivergence (linearizedField flux source graph (axis index)) pos * test pos)
    (g := fun _ => (0 : ℝ)) (fun pos member => by simp [control.linearizedField_divergence openDomain margin member])
  simp [zeroIntegral]

end Cartan.DivergenceJets
