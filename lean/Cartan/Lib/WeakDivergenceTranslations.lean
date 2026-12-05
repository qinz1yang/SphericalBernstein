-- Adapted from code by Zhengyang Zhang (Apache-2.0)
import Cartan.Lib.PhysicalJetWeakEquation

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace Cartan.WeakDivergenceTranslations

open DivergenceJets

variable {dim : ℕ} {domain supportSet : Set (Space dim)}

private theorem small_shifts (compact : IsCompact supportSet) (openDomain : IsOpen domain)
    (inside : supportSet ⊆ domain) (direction : Space dim) :
    ∃ radius > 0, ∃ neighborhood : Set (Space dim), IsCompact neighborhood ∧ neighborhood ⊆ domain ∧
      ∀ step ∈ ball (0 : ℝ) radius, ∀ point ∈ supportSet, point + step • direction ∈ neighborhood := by
  obtain ⟨width, positive, fits⟩ := compact.exists_cthickening_subset_open openDomain inside
  have denom : 0 < ‖direction‖ + 1 := by positivity
  refine ⟨width / (‖direction‖ + 1), div_pos positive denom, cthickening width supportSet,
    compact.cthickening, fits, ?_⟩
  intro step small point member
  apply mem_cthickening_of_dist_le _ point width _ member
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ denom] at small
  nlinarith [abs_nonneg step]

theorem hasDerivAt_translated_pair {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Space dim → Target} {probe : Space dim → Target →L[ℝ] ℝ}
    (compact : IsCompact supportSet) (openDomain : IsOpen domain) (inside : supportSet ⊆ domain)
    (fieldReg : ContDiffOn ℝ 1 field domain) (probeCont : ContinuousOn probe supportSet)
    (direction : Space dim) :
    HasDerivAt (fun step : ℝ => ∫ point in supportSet, probe point (field (point + step • direction)))
      (∫ point in supportSet, probe point (fderiv ℝ field point direction)) 0 := by
  obtain ⟨radius, positive, neighbor, closedBound, fits, shifts⟩ := small_shifts compact openDomain inside direction
  have dirCont : ContinuousOn (fun point => fderiv ℝ field point direction) domain :=
    (fieldReg.continuousOn_fderiv_of_isOpen openDomain le_rfl).clm_apply continuousOn_const
  obtain ⟨fieldBound, fieldEst⟩ := closedBound.exists_bound_of_continuousOn (dirCont.mono fits)
  obtain ⟨probeBound, probeEst⟩ := compact.exists_bound_of_continuousOn probeCont
  have measurableSet := compact.measurableSet
  have pointwise (step) (small : step ∈ ball (0 : ℝ) radius) :
      ContinuousOn (fun point => probe point (field (point + step • direction))) supportSet :=
    probeCont.clm_apply (fieldReg.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      (fun point member => fits (shifts step small point member)))
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict supportSet)
    (F := fun step point => probe point (field (point + step • direction)))
    (F' := fun step point => probe point (fderiv ℝ field (point + step • direction) direction))
    (bound := fun _ => |probeBound| * |fieldBound|) (ball_mem_nhds (0 : ℝ) positive)
    (eventually_of_mem (ball_mem_nhds 0 positive) fun step small => (pointwise step small).aestronglyMeasurable measurableSet)
    ((pointwise 0 (mem_ball_self positive)).integrableOn_compact compact)
    (by simpa only [zero_smul, add_zero] using (probeCont.clm_apply (dirCont.mono inside)).aestronglyMeasurable
          (μ := volume) measurableSet)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet] with point member
      intro step small
      apply ((probe point).le_opNorm _).trans
      exact mul_le_mul ((probeEst point member).trans (le_abs_self _))
        ((fieldEst _ (shifts step small point member)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
    (integrableOn_const compact.measure_lt_top.ne)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet] with point member
      intro step small
      have here := fits (shifts step small point member)
      have line : HasDerivAt (fun param : ℝ => point + param • direction) direction step :=
        (((hasDerivAt_id' step).smul_const direction).const_add point).congr_deriv (one_smul ℝ direction)
      exact (probe point).hasFDerivAt.comp_hasDerivAt step
        (((fieldReg.contDiffAt (openDomain.mem_nhds here)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt step line))
  simpa only [zero_smul, add_zero] using result.2

theorem linearized_weak {field : Space dim → Space dim} {source test : Space dim → ℝ}
    (openDomain : IsOpen domain) (fieldReg : ContDiffOn ℝ 1 field domain) (sourceReg : ContDiffOn ℝ 1 source domain)
    (weak : ∀ probe : Space dim → ℝ, ContDiff ℝ 1 probe → HasCompactSupport probe → tsupport probe ⊆ domain →
      (∫ point in domain, fderiv ℝ probe point (field point)) = -∫ point in domain, source point * probe point)
    (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain)
    (direction : Space dim) :
    (∫ point in domain, fderiv ℝ test point (fderiv ℝ field point direction)) =
      ∫ point in domain, source point * fderiv ℝ test point direction := by
  let supportSet := tsupport test
  have compactSet : IsCompact supportSet := compact
  have gradient := hasDerivAt_translated_pair compactSet openDomain inside fieldReg
    (testReg.continuous_fderiv one_ne_zero).continuousOn direction
  let action (point : Space dim) := test point • (1 : ℝ →L[ℝ] ℝ)
  have sourcePair := hasDerivAt_translated_pair (probe := action) compactSet openDomain inside sourceReg
    (testReg.continuous.smul continuous_const).continuousOn direction
  have sourceDeriv : HasDerivAt (fun step : ℝ => ∫ point in supportSet, source (point + step • direction) * test point)
      (∫ point in supportSet, fderiv ℝ source point direction * test point) 0 := by
    simpa only [action, smul_apply, one_apply_eq_self, smul_eq_mul, mul_comm] using sourcePair
  have small := small_shifts compactSet openDomain inside direction
  obtain ⟨radius, positive, neighbor, _, fits, shifts⟩ := small
  have relation : (fun step : ℝ => ∫ point in supportSet, fderiv ℝ test point (field (point + step • direction)))
      =ᶠ[𝓝 0] fun step => -(∫ point in supportSet, source (point + step • direction) * test point) := by
    filter_upwards [ball_mem_nhds 0 positive] with step short
    let shifted := test ∘ Homeomorph.subRight (step • direction)
    have shiftedReg : ContDiff ℝ 1 shifted := testReg.comp (contDiff_id.sub contDiff_const)
    have shiftedCompact : HasCompactSupport shifted := compact.comp_homeomorph _
    have shiftedInside : tsupport shifted ⊆ domain := by
      intro point member
      rw [show shifted = test ∘ Homeomorph.subRight (step • direction) from rfl, tsupport_comp_eq_preimage] at member
      simpa using fits (shifts step short (point - step • direction) member)
    have idn := weak shifted shiftedReg shiftedCompact shiftedInside
    have shiftDeriv (point) : fderiv ℝ shifted point = fderiv ℝ test (point - step • direction) :=
      fderiv_comp_sub (f := test) _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point outside => by
      rw [fderiv_of_notMem_tsupport ℝ (fun member => outside (shiftedInside member)), zero_apply]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point outside => by
        rw [image_eq_zero_of_notMem_tsupport (fun member => outside (shiftedInside member)), mul_zero])] at idn
    rw [← integral_add_right_eq_self (fun point => fderiv ℝ shifted point (field point)) (step • direction),
        ← integral_add_right_eq_self (fun point => source point * shifted point) (step • direction)] at idn
    simp only [shiftDeriv, shifted, Function.comp_apply, Homeomorph.subRight_apply, add_sub_cancel_right] at idn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point outside => by rw [fderiv_of_notMem_tsupport ℝ outside,
          zero_apply]), setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun point outside => by rw [image_eq_zero_of_notMem_tsupport outside, mul_zero])]
    exact idn
  have differentiated := (gradient.congr_of_eventuallyEq relation.symm).unique sourceDeriv.neg
  have restrictTest {field : Space dim → ℝ} (zero : ∀ point ∉ supportSet, field point = 0) :
      (∫ point in domain, field point) = ∫ point in supportSet, field point := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point outside => zero point (fun member => outside (inside member))),
      setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  rw [integralByPartsOn openDomain sourceReg testReg compact inside direction,
    restrictTest (fun point outside => by rw [fderiv_of_notMem_tsupport ℝ outside, zero_apply]),
    restrictTest (fun point outside => by rw [image_eq_zero_of_notMem_tsupport outside, mul_zero])]
  exact differentiated

end Cartan.WeakDivergenceTranslations
