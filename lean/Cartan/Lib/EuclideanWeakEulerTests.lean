import Cartan.Lib.PhysicalJetWeakEquation

noncomputable section

open MeasureTheory Set Cartan.DivergenceJets
open scoped ContDiff

namespace Cartan.EuclideanWeakEulerTests

theorem fieldDivergence_eq_of_tests {dim : ℕ} {domain : Set (Space dim)}
    {field : Space dim → Space dim} {source : Space dim → ℝ}
    (openDomain : IsOpen domain) (fieldReg : ContDiffOn ℝ 1 field domain)
    (sourceCont : ContinuousOn source domain)
    (weak : ∀ test : Space dim → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ domain →
      ∫ pos in domain, fderiv ℝ test pos (field pos) + source pos * test pos = 0) :
    EqOn (fieldDivergence field) source domain := by
  have divCont : ContinuousOn (fieldDivergence field) domain := by
    unfold fieldDivergence
    apply continuousOn_finsetSum
    intro index _ pos member
    have derivCont := (fieldReg.contDiffAt (openDomain.mem_nhds member)).continuousAt_fderiv one_ne_zero
    exact ((EuclideanSpace.proj index (𝕜 := ℝ)).continuous.continuousAt.comp
      (derivCont.clm_apply (continuousAt_const (y := axis index)))).continuousWithinAt
  let residual := fun pos => source pos - fieldDivergence field pos
  have residualCont : ContinuousOn residual domain := sourceCont.sub divCont
  have vanish : ∀ᵐ pos ∂volume, pos ∈ domain → residual pos = 0 := by
    apply openDomain.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (residualCont.locallyIntegrableOn openDomain.measurableSet)
    intro test smooth compact inside
    have testOne : ContDiff ℝ 1 test := smooth.of_le (by simp)
    have derivInt : Integrable (fun pos => fderiv ℝ test pos (field pos)) := by
      apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport test)
      · exact ContinuousOn.integrableOn_compact compact
          ((testOne.continuous_fderiv one_ne_zero).continuousOn.clm_apply
            (fieldReg.continuousOn.mono inside))
      · intro pos outside
        simp [fderiv_of_notMem_tsupport ℝ outside]
    have srcInt := (integrable_mul_local_test sourceCont smooth.continuous compact inside).integrableOn
      (s := domain)
    have divInt := (integrable_mul_local_test divCont smooth.continuous compact inside).integrableOn
      (s := domain)
    have pairing := weak test smooth compact inside
    rw [integral_add derivInt.integrableOn srcInt,
      fieldDivergence_weak openDomain fieldReg testOne compact inside] at pairing
    calc
      (∫ pos, test pos • residual pos) = ∫ pos in domain, test pos • residual pos := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro pos outside
        rw [image_eq_zero_of_notMem_tsupport (fun member => outside (inside member)), zero_smul]
      _ = ∫ pos in domain, source pos * test pos - fieldDivergence field pos * test pos := by
        apply setIntegral_congr_fun openDomain.measurableSet
        intro pos _
        change test pos * (source pos - fieldDivergence field pos) = _
        ring
      _ = 0 := by rw [integral_sub srcInt divInt]; linarith
  have everywhere : EqOn residual (fun _ => 0) domain :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' openDomain.measurableSet).2 vanish)
      openDomain residualCont continuousOn_const
  intro pos member
  exact (sub_eq_zero.mp (everywhere member)).symm

end Cartan.EuclideanWeakEulerTests
