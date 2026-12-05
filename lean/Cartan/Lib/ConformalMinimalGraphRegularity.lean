import Cartan.Lib.TerminalMinimalGraphCharts

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Topology

namespace Cartan.ConformalMinimalGraphRegularity

open DivergenceJets EuclideanGraphSlopeEnergy ScalarSlopeEquationSmoothness

variable {dim : ℕ} {domain : Set (Space dim)}

theorem divergence_of_tests {field : Space dim → Space dim} {forcing : Space dim → ℝ}
    (openDomain : IsOpen domain) (reg : ContDiffOn ℝ 1 field domain) (cont : ContinuousOn forcing domain)
    (tests : ∀ test : Space dim → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ domain →
      (∫ pos in domain, fderiv ℝ test pos (field pos)) = -∫ pos in domain, forcing pos * test pos) :
    EqOn (fieldDivergence field) forcing domain := by
  have divCont : ContinuousOn (fieldDivergence field) domain := by
    apply continuousOn_finsetSum
    intro index _
    exact (EuclideanSpace.proj index (𝕜 := ℝ)).continuous.comp_continuousOn
      ((reg.continuousOn_fderiv_of_isOpen openDomain le_rfl).clm_apply continuousOn_const)
  let residual := fieldDivergence field - forcing
  have resCont : ContinuousOn residual domain := divCont.sub cont
  have zero := openDomain.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (resCont.locallyIntegrableOn openDomain.measurableSet) (by
      intro test smooth compact inside
      have agree := tests test smooth compact inside
      rw [fieldDivergence_weak openDomain reg (smooth.of_le (by simp)) compact inside, neg_inj] at agree
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain) (fun pos outside => by
        rw [image_eq_zero_of_notMem_tsupport (fun member => outside (inside member)), zero_smul])]
      simp only [residual, smul_eq_mul, Pi.sub_apply, mul_sub]
      simp_rw [mul_comm (test _)]
      rw [integral_sub ((integrable_mul_local_test divCont smooth.continuous compact inside).integrableOn)
        ((integrable_mul_local_test cont smooth.continuous compact inside).integrableOn), agree, sub_self])
  have vanishes : EqOn residual 0 domain := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' openDomain.measurableSet).2 zero) openDomain resCont continuousOn_const
  intro pos member
  exact sub_eq_zero.mp (vanishes member)

theorem divergence_scalar_mul {field : Space dim → Space dim} {scalar : Space dim → ℝ} {pos : Space dim}
    (fieldReg : DifferentiableAt ℝ field pos) (scalarReg : DifferentiableAt ℝ scalar pos) :
    fieldDivergence (fun point => scalar point • field point) pos =
      scalar pos * fieldDivergence field pos + fderiv ℝ scalar pos (field pos) := by
  rw [eval_eq_sum_axis (fderiv ℝ scalar pos) (field pos)]
  simp only [fieldDivergence, fderiv_fun_smul scalarReg fieldReg, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

def weightedSource (weight : Space dim × ℝ → ℝ) (jet : Jet dim) : ℝ :=
  let site := (jet.1, jet.2.1)
  let slope := jet.2.2
  (fderiv ℝ weight site (0, 1) * factor slope -
    fderiv ℝ weight site (flux slope, inner ℝ slope (flux slope))) / weight site

theorem weightedSource_smooth {weight : Space dim × ℝ → ℝ} (reg : ContDiff ℝ ∞ weight)
    (positive : ∀ site, 0 < weight site) : ContDiff ℝ ∞ (weightedSource weight) := by
  let site := fun jet : Jet dim => (jet.1, jet.2.1)
  let slope := fun jet : Jet dim => jet.2.2
  have siteReg : ContDiff ℝ ∞ site := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have slopeReg : ContDiff ℝ ∞ slope := contDiff_snd.comp contDiff_snd
  have flow := flux_smooth.comp slopeReg
  have deriv := (reg.fderiv_right (m := ∞) (by simp)).comp siteReg
  exact (((deriv.clm_apply contDiff_const).mul (factor_smooth.comp slopeReg)).sub
    (deriv.clm_apply (flow.prodMk (slopeReg.inner ℝ flow)))).div (reg.comp siteReg) (fun jet => (positive _).ne')

theorem smooth_of_weighted_area_tests (dimension : 1 ≤ dim) (openDomain : IsOpen domain)
    {weight : Space dim × ℝ → ℝ} (weightReg : ContDiff ℝ ∞ weight) (positive : ∀ site, 0 < weight site)
    {graph : Space dim → ℝ} (regular : ContDiffOn ℝ 2 graph domain)
    (tests : ∀ test : Space dim → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ domain →
      (∫ pos in domain, weight (pos, graph pos) * fderiv ℝ test pos (flux (gradient graph pos))) =
        -∫ pos in domain, fderiv ℝ weight (pos, graph pos) (0, 1) * factor (gradient graph pos) * test pos) :
    ContDiffOn ℝ ∞ graph domain := by
  let site := fun pos : Space dim => (pos, graph pos)
  let scalar := weight ∘ site
  let speed := flux ∘ gradient graph
  let jac := fun pos => fderiv ℝ weight (site pos) (0, 1) * factor (gradient graph pos)
  have siteReg : ContDiffOn ℝ 1 site domain := contDiffOn_id.prodMk (regular.of_le (by decide))
  have scalarReg : ContDiffOn ℝ 1 scalar domain := (weightReg.of_le (by simp)).comp_contDiffOn siteReg
  have jetReg : ContDiffOn ℝ 1 (firstJet graph) domain := fun pos member =>
    (contDiffAt_firstJet (regular.contDiffAt (openDomain.mem_nhds member))).contDiffWithinAt
  have gradReg : ContDiffOn ℝ 1 (gradient graph) domain := contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn jetReg)
  have speedReg : ContDiffOn ℝ 1 speed domain := (flux_smooth.of_le (by simp)).comp_contDiffOn gradReg
  have jacReg : ContinuousOn jac domain :=
    (((weightReg.fderiv_right (m := ∞) (by simp)).continuous.comp_continuousOn siteReg.continuousOn).clm_apply
      continuousOn_const).mul (factor_smooth.continuous.comp_continuousOn gradReg.continuousOn)
  have total : EqOn (fieldDivergence (fun pos => scalar pos • speed pos)) jac domain :=
    divergence_of_tests openDomain (scalarReg.smul speedReg) jacReg (fun test smooth compact inside => by
      simpa only [scalar, speed, jac, site, Function.comp_apply, map_smul, smul_eq_mul] using tests test smooth compact inside)
  have equation (pos) (member : pos ∈ domain) : fieldDivergence speed pos = weightedSource weight (firstJet graph pos) := by
    have here := openDomain.mem_nhds member
    have graphDiff := (regular.contDiffAt here).differentiableAt (by decide)
    have scalarDiff := ((weightReg.differentiable (by simp) _).hasFDerivAt.comp pos
      ((hasFDerivAt_id pos (𝕜 := ℝ)).prodMk graphDiff.hasFDerivAt)).fderiv
    have identity := total member
    rw [divergence_scalar_mul ((speedReg.contDiffAt here).differentiableAt one_ne_zero)
      ((scalarReg.contDiffAt here).differentiableAt one_ne_zero)] at identity
    change fderiv ℝ scalar pos = _ at scalarDiff
    rw [scalarDiff] at identity
    change weight (site pos) * fieldDivergence speed pos + fderiv ℝ weight (site pos)
      (speed pos, fderiv ℝ graph pos (speed pos)) = jac pos at identity
    rw [← inner_gradient_left] at identity
    apply (eq_div_iff (positive (site pos)).ne').2
    change fieldDivergence speed pos * weight (site pos) = jac pos -
      fderiv ℝ weight (site pos) (speed pos, inner ℝ (gradient graph pos) (speed pos))
    linarith
  intro pos member
  have near : ∀ᶠ loc in 𝓝 pos, ‖gradient graph loc‖ < ‖gradient graph pos‖ + 1 :=
    (gradReg.continuousOn.continuousAt (openDomain.mem_nhds member)).norm.eventually_lt_const (by linarith)
  obtain ⟨patch, fits, patchOpen, patchMem⟩ := _root_.mem_nhds_iff.mp (inter_mem (openDomain.mem_nhds member) near)
  have sub : patch ⊆ domain := fun loc here => (fits here).1
  have localReg := TerminalMinimalGraphCharts.smooth_of_weak_prescribed_graph dimension patchOpen (regular.mono sub)
    (fun loc here => (fits here).2.le) (weightedSource_smooth weightReg positive) (by
      intro test testReg compact inside
      change (∫ loc in patch, fderiv ℝ test loc (speed loc)) = _
      rw [fieldDivergence_weak patchOpen (speedReg.mono sub) testReg compact inside]
      exact congrArg Neg.neg (setIntegral_congr_fun patchOpen.measurableSet
        (fun loc here => congrArg (· * test loc) (equation loc (sub here)))))
  exact (localReg.contDiffAt (patchOpen.mem_nhds patchMem)).contDiffWithinAt

end Cartan.ConformalMinimalGraphRegularity
