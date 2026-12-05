import Cartan.Lib.WeakTraceBallApproximation
import Cartan.Lib.ClassicalDivergenceMoser
import Cartan.Lib.EuclideanWeakEulerTests
import Cartan.Lib.PhysicalHessianChartHolder

noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.WeakTraceInteriorRecovery

open DivergenceJets WeakTraceBallApproximation

variable {dim : ℕ} {domain : Set (Vec dim)}
  {value field : Vec dim → ℝ} {derivative : Vec dim → Vec dim}

theorem gradient_ae_of_scalar_rep (domainOpen : IsOpen domain)
    (gradientMem : MemLp derivative 2 (volume.restrict domain))
    (weak : DeGiorgi.HasWeakGrad derivative value domain)
    (smooth : ContDiffOn ℝ 1 field domain) (equal : value =ᵐ[volume.restrict domain] field) :
    derivative =ᵐ[volume.restrict domain] gradient field := by
  have coordinate (index : Fin dim) : ∀ᵐ point ∂volume.restrict domain,
      derivative point index = fderiv ℝ field point (axis index) := by
    let first := fun point => derivative point index
    let second := fun point => fderiv ℝ field point (axis index)
    have mem : MemLp first 2 (volume.restrict domain) :=
      (EuclideanSpace.proj (𝕜 := ℝ) index).comp_memLp' gradientMem
    have locallyInt := mem.locallyIntegrable (by norm_num)
    have continuousSecond : ContinuousOn second domain := fun point inside =>
      (((smooth.contDiffAt (domainOpen.mem_nhds inside)).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    have vanishes : ∀ᵐ point ∂volume, point ∈ domain → first point - second point = 0 := by
      apply domainOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((locallyIntegrableOn_of_locallyIntegrable_restrict locallyInt).sub
          (continuousSecond.locallyIntegrableOn domainOpen.measurableSet))
      intro test testSmooth compact inside
      have byParts := integralByPartsOn domainOpen smooth (testSmooth.of_le (by simp)) compact inside
        (axis index)
      have input := weak index test testSmooth compact inside
      have same : (∫ point in domain, value point * fderiv ℝ test point (axis index)) =
          ∫ point in domain, field point * fderiv ℝ test point (axis index) := by
        exact integral_congr_ae (equal.mul EventuallyEq.rfl)
      have firstInt : IntegrableOn (fun point => first point * test point) domain := by
        simpa only [IntegrableOn, smul_eq_mul, mul_comm] using
          locallyInt.integrable_smul_left_of_hasCompactSupport testSmooth.continuous compact
      have secondInt := (integrable_mul_local_test continuousSecond testSmooth.continuous compact inside).integrableOn (s := domain)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain) (fun point outside => by
        change test point • (first point - second point) = 0
        rw [image_eq_zero_of_notMem_tsupport (fun member => outside (inside member)), zero_smul])]
      simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
      simp_rw [mul_comm (test _)]
      rw [integral_sub firstInt secondInt]
      change (∫ point in domain, derivative point index * test point) -
        (∫ point in domain, fderiv ℝ field point (axis index) * test point) = 0
      change (∫ point in domain, value point * fderiv ℝ test point (axis index)) =
        -(∫ point in domain, derivative point index * test point) at input
      linarith
    filter_upwards [(ae_restrict_iff' domainOpen.measurableSet).mpr vanishes] with point zero
    exact sub_eq_zero.mp zero
  filter_upwards [ae_all_iff.mpr coordinate] with point allCoordinates
  ext index
  exact (allCoordinates index).trans (gradient_coordinate field point index).symm

theorem classical_and_represents_of_scalar_rep {data : SmoothData dim}
    (domainOpen : IsOpen domain) (weak : WeakSolutionOn domain data value derivative)
    (smooth : ContDiffOn ℝ ∞ field domain) (equal : value =ᵐ[volume.restrict domain] field) :
    ClassicalOn domain data field ∧ RepresentsOn domain value derivative field := by
  have gradEq := gradient_ae_of_scalar_rep domainOpen weak.derivativeMemLp weak.weakGradient
    (smooth.of_le (by simp)) equal
  let flux := fun point => data.principal point (gradient field point)
  have fluxSmooth : ContDiffOn ℝ 1 flux domain := by
    intro point inside
    have atPoint := smooth.contDiffAt (domainOpen.mem_nhds inside)
    have gradSmooth : ContDiffAt ℝ ∞ (gradient field) point :=
      (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp point
        (atPoint.fderiv_right (by simp))
    exact ((data.principalSmooth.contDiffAt.clm_apply gradSmooth).of_le (by simp)).contDiffWithinAt
  let source := fun point => data.potential point * field point - data.load point
  have potentialCont := data.potentialSmooth.continuous.continuousOn.mul smooth.continuousOn
  have sourceCont : ContinuousOn source domain := potentialCont.sub data.loadSmooth.continuous.continuousOn
  have identity : EqOn (DivergenceJets.fieldDivergence flux) source domain := by
    apply EuclideanWeakEulerTests.fieldDivergence_eq_of_tests domainOpen fluxSmooth sourceCont
    intro test testSmooth compact inside
    have fluxInt : IntegrableOn (fun point => fderiv ℝ test point (flux point)) domain := by
      apply Integrable.integrableOn
      apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport test)
      · exact ContinuousOn.integrableOn_compact compact
          ((testSmooth.continuous_fderiv (by simp)).continuousOn.clm_apply (fluxSmooth.continuousOn.mono inside))
      · intro point outside
        simp [fderiv_of_notMem_tsupport ℝ outside]
    have potInt := (integrable_mul_local_test potentialCont testSmooth.continuous compact inside).integrableOn (s := domain)
    have loadInt := (integrable_mul_local_test (data.loadSmooth.continuous.continuousOn (s := domain))
      testSmooth.continuous compact inside).integrableOn (s := domain)
    have pairing := weak.equation test testSmooth compact inside
    have replacement : (∫ point in domain, fderiv ℝ test point (flux point) +
        data.potential point * field point * test point) = ∫ point in domain, data.load point * test point := by
      refine Eq.trans (integral_congr_ae ?_) pairing
      filter_upwards [equal, gradEq] with point scalar vector
      simp [flux, scalar, vector, inner_gradient_right]
    calc
      _ = ∫ point in domain, (fderiv ℝ test point (flux point) + data.potential point * field point * test point) -
          data.load point * test point := by
        apply setIntegral_congr_fun domainOpen.measurableSet
        intro point _
        dsimp [source]
        ring
      _ = 0 := by
        have combined : IntegrableOn (fun point => fderiv ℝ test point (flux point) +
            data.potential point * field point * test point) domain := fluxInt.add potInt
        rw [integral_sub combined loadInt, replacement, sub_self]
  refine ⟨⟨smooth, ?_⟩, equal, gradEq⟩
  intro point inside
  have divEq := PhysicalHessianChartHolder.divergence_eq
    ((fluxSmooth.contDiffAt (domainOpen.mem_nhds inside)).differentiableAt one_ne_zero)
  change -EllipticRegularity.fieldDivergence flux point + data.potential point * field point = _
  rw [divEq, identity inside]
  dsimp [source]
  ring

end Cartan.WeakTraceInteriorRecovery
