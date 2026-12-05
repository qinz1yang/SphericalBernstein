import Cartan.Lib.PhysicalJetWeakEquation

noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.FiniteRegularitySlopeEquation

open DivergenceJets

variable {dim : ℕ} {domain : Set (Space dim)}

private theorem test_derivative {test : Space dim → ℝ} (regular : ContDiff ℝ 2 test)
    (direction : Space dim) : ContDiff ℝ 1 (directionalSlope test direction) :=
  (regular.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

private theorem test_mixed {test : Space dim → ℝ} (regular : ContDiff ℝ 2 test)
    (point left right : Space dim) :
    fderiv ℝ (directionalSlope test left) point right = fderiv ℝ (directionalSlope test right) point left := by
  have deriv := ((regular.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero point).hasFDerivAt
  have formula (direction : Space dim) := (ContinuousLinearMap.apply ℝ ℝ direction).hasFDerivAt.comp point deriv
  rw [show fderiv ℝ (directionalSlope test left) point = _ from (formula left).fderiv,
    show fderiv ℝ (directionalSlope test right) point = _ from (formula right).fderiv]
  exact (regular.contDiffAt.isSymmSndFDerivAt (by simp)).eq right left

theorem directional_flux_test {field : Space dim → Space dim} (openDomain : IsOpen domain)
    (fieldReg : ContDiffOn ℝ 1 field domain) {test : Space dim → ℝ} (testReg : ContDiff ℝ 2 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) (direction : Space dim) :
    (∫ point in domain, fderiv ℝ test point (fderiv ℝ field point direction)) =
      ∫ point in domain, fieldDivergence field point * directionalSlope test direction point := by
  let component := fun (index : Fin dim) (point : Space dim) => field point index
  have coordReg (index) : ContDiffOn ℝ 1 (component index) domain :=
    (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.comp_contDiffOn fieldReg
  have coordDeriv (index) (point) (member : point ∈ domain) :
      fderiv ℝ (component index) point direction = (fderiv ℝ field point direction) index :=
    congrArg (fun op : Space dim →L[ℝ] ℝ => op direction)
      (((EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.comp point
        ((fieldReg.contDiffAt (openDomain.mem_nhds member)).differentiableAt one_ne_zero).hasFDerivAt).fderiv)
  have supp (vector : Space dim) : tsupport (directionalSlope test vector) ⊆ domain :=
    (tsupport_fderiv_apply_subset ℝ vector).trans inside
  have leftInt (index : Fin dim) : IntegrableOn (fun point =>
      fderiv ℝ (component index) point direction * directionalSlope test (axis index) point) domain := by
    apply Integrable.integrableOn
    apply integrable_mul_local_test (domain := domain) _ (test_derivative testReg _).continuous
      (compact.fderiv_apply (𝕜 := ℝ) _) (supp _)
    intro point member
    exact (((coordReg index).contDiffAt (openDomain.mem_nhds member)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  have rightInt (index : Fin dim) : IntegrableOn (fun point =>
      component index point * fderiv ℝ (directionalSlope test direction) point (axis index)) domain := by
    apply Integrable.integrableOn
    exact integrable_mul_local_test (coordReg index).continuousOn
      (((test_derivative testReg direction).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((compact.fderiv_apply (𝕜 := ℝ) direction).fderiv_apply (𝕜 := ℝ) _)
      ((tsupport_fderiv_apply_subset ℝ _).trans (supp _))
  calc
    _ = ∫ point in domain, ∑ index, fderiv ℝ (component index) point direction *
          directionalSlope test (axis index) point := by
      apply setIntegral_congr_fun openDomain.measurableSet
      intro point member
      simp only [coordDeriv _ point member]
      exact eval_eq_sum_axis ..
    _ = ∑ index, ∫ point in domain, _ := integral_finsetSum _ (fun index _ => leftInt index)
    _ = ∑ index, -∫ point in domain, component index point *
          fderiv ℝ (directionalSlope test direction) point (axis index) := by
      apply Finset.sum_congr rfl
      intro index _
      simp_rw [← test_mixed testReg _ (axis index) direction]
      rw [integralByPartsOn openDomain (coordReg index) (test_derivative testReg (axis index))
        (compact.fderiv_apply (𝕜 := ℝ) _) (supp _) direction, neg_neg]
    _ = -(∫ point in domain, ∑ index, component index point *
          fderiv ℝ (directionalSlope test direction) point (axis index)) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum _ (fun index _ => rightInt index)]
    _ = -(∫ point in domain, fderiv ℝ (directionalSlope test direction) point (field point)) := by
      congr 1
      exact setIntegral_congr_fun openDomain.measurableSet (fun point _ => (eval_eq_sum_axis ..).symm)
    _ = _ := by
      rw [fieldDivergence_weak openDomain fieldReg (test_derivative testReg direction)
        (compact.fderiv_apply (𝕜 := ℝ) _) (supp _), neg_neg]

theorem derivative_flux_sub_divergence {field : Space dim → Space dim} (openDomain : IsOpen domain)
    (fieldReg : ContDiffOn ℝ 1 field domain) {test : Space dim → ℝ} (testReg : ContDiff ℝ 2 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) (direction : Space dim) :
    (∫ point in domain, fderiv ℝ test point
      (fderiv ℝ field point direction - fieldDivergence field point • direction)) = 0 := by
  have fieldDCont : ContinuousOn (fderiv ℝ field) domain := fun point member =>
    ((fieldReg.contDiffAt (openDomain.mem_nhds member)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have testDCont := (testReg.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).continuous_fderiv one_ne_zero
  have derivInt : IntegrableOn (fun point => fderiv ℝ test point (fderiv ℝ field point direction)) domain := by
    apply Integrable.integrableOn
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport test)
    · exact ContinuousOn.integrableOn_compact compact
        (testDCont.continuousOn.clm_apply ((fieldDCont.mono inside).clm_apply continuousOn_const))
    · intro point outside
      simp [(notMem_tsupport_iff_eventuallyEq.mp outside).fderiv_eq]
  have divCont : ContinuousOn (fieldDivergence field) domain := by
    unfold fieldDivergence
    exact continuousOn_finsetSum _ fun index _ => (EuclideanSpace.proj index (𝕜 := ℝ)).continuous.comp_continuousOn
      (fieldDCont.clm_apply continuousOn_const)
  have divInt := (integrable_mul_local_test divCont (test_derivative testReg direction).continuous
    (compact.fderiv_apply (𝕜 := ℝ) _) ((tsupport_fderiv_apply_subset ℝ _).trans inside)).integrableOn (s := domain)
  simp only [map_sub, map_smul, smul_eq_mul]
  change (∫ point in domain, fderiv ℝ test point (fderiv ℝ field point direction) -
    fieldDivergence field point * directionalSlope test direction point) = 0
  rw [integral_sub derivInt divInt, directional_flux_test openDomain fieldReg testReg compact inside, sub_self]

theorem c2_slope_weak {flux : Jet dim → Space dim} {source : Jet dim → ℝ} {graph test : Space dim → ℝ}
    (openDomain : IsOpen domain) (regular : ContDiffOn ℝ 2 graph domain)
    (fluxRegular : ∀ point ∈ domain, ContDiffAt ℝ 1 flux (firstJet graph point))
    (equation : ∀ point ∈ domain, divergence flux graph point = source (firstJet graph point))
    (testReg : ContDiff ℝ 2 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain)
    (direction : Space dim) : (∫ point in domain, fderiv ℝ test point
      (linearizedField flux source graph direction point)) = 0 := by
  have reg (point) (member : point ∈ domain) := regular.contDiffAt (openDomain.mem_nhds member)
  have compReg (point) (member : point ∈ domain) : ContDiffAt ℝ 1 (flux ∘ firstJet graph) point :=
    (fluxRegular point member).comp point (contDiffAt_firstJet (reg point member))
  refine (setIntegral_congr_fun openDomain.measurableSet ?_).trans
    (derivative_flux_sub_divergence openDomain (fun point member => (compReg point member).contDiffWithinAt)
      testReg compact inside direction)
  intro point member
  dsimp only
  rw [← divergence_eq_fieldDivergence ((compReg point member).differentiableAt one_ne_zero), equation point member,
    fderiv_flux_firstJet (reg point member) ((fluxRegular point member).differentiableAt one_ne_zero)]
  unfold linearizedField linearizedForcing
  congr 1
  abel

end Cartan.FiniteRegularitySlopeEquation
