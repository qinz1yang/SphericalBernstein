import Cartan.Lib.PhysicalChamberJets

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PlaneParametricEulerEquation

abbrev Plane := ℝ × ℝ
abbrev Point := Vec 4
abbrev Jet := Point × Point × Point
abbrev axis := PhysicalChamberJets.axis

def tangent {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (field : Plane → Target) (index : Fin 2) (site : Plane) := fderiv ℝ field site (axis index)

def jet (field : Plane → Point) (site : Plane) : Jet := (field site, tangent field 0 site, tangent field 1 site)

def baseIn : Point →L[ℝ] Jet := ContinuousLinearMap.inl ℝ _ _
def firstIn : Point →L[ℝ] Jet := (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
def secondIn : Point →L[ℝ] Jet := (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)

def coefficient (density : Jet → ℝ) (field : Plane → Point) (slot : Point →L[ℝ] Jet) (site : Plane) : Point →L[ℝ] ℝ :=
  (fderiv ℝ density (jet field site)).comp slot

def residual (density : Jet → ℝ) (field : Plane → Point) (site : Plane) : Point →L[ℝ] ℝ :=
  coefficient density field baseIn site - tangent (coefficient density field firstIn) 0 site -
    tangent (coefficient density field secondIn) 1 site

theorem jet_regular {field : Plane → Point} {site : Plane} (reg : ContDiffAt ℝ 2 field site) :
    ContDiffAt ℝ 1 (jet field) site :=
  (reg.of_le (by decide)).prodMk <| ((reg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).prodMk
    ((reg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)

theorem coefficient_regular {field : Plane → Point} {density : Jet → ℝ} {site : Plane}
    (reg : ContDiffAt ℝ 2 field site) (densityReg : ContDiffAt ℝ 2 density (jet field site)) (slot : Point →L[ℝ] Jet) :
    ContDiffAt ℝ 1 (coefficient density field slot) site :=
  ((densityReg.fderiv_right (m := 1) (by decide)).comp site (jet_regular reg)).clm_comp contDiffAt_const

theorem residual_continuousAt {field : Plane → Point} {density : Jet → ℝ} {site : Plane}
    (reg : ContDiffAt ℝ 2 field site) (densityReg : ContDiffAt ℝ 2 density (jet field site)) :
    ContinuousAt (residual density field) site := by
  have coeff := coefficient_regular reg densityReg
  exact ((coeff baseIn).continuousAt.sub (((coeff firstIn).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)).sub
    (((coeff secondIn).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)

theorem rate_divergence {field speed : Plane → Point} {density : Jet → ℝ} {site : Plane}
    (reg : ContDiffAt ℝ 2 field site) (densityReg : ContDiffAt ℝ 2 density (jet field site)) (speedReg : DifferentiableAt ℝ speed site) :
    fderiv ℝ density (jet field site) (jet speed site) = residual density field site (speed site) +
      tangent (fun loc => coefficient density field firstIn loc (speed loc)) 0 site +
      tangent (fun loc => coefficient density field secondIn loc (speed loc)) 1 site := by
  have product (slot : Point →L[ℝ] Jet) (index : Fin 2) : tangent (fun loc => coefficient density field slot loc (speed loc)) index site =
      coefficient density field slot site (tangent speed index site) + tangent (coefficient density field slot) index site (speed site) := by
    have h := ((coefficient_regular reg densityReg slot).differentiableAt one_ne_zero).hasFDerivAt.clm_apply speedReg.hasFDerivAt
    rw [tangent, h.fderiv]; rfl
  rw [product, product]
  have split : jet speed site = baseIn (speed site) + firstIn (tangent speed 0 site) + secondIn (tangent speed 1 site) := by
    simp [jet, baseIn, firstIn, secondIn, Prod.mk_add_mk]
  rw [split, map_add, map_add]
  simp only [residual, sub_apply, coefficient, ContinuousLinearMap.comp_apply]
  abel

theorem localized_derivative {domain : Set Plane} {field test : Plane → ℝ}
    (reg : ∀ site ∈ domain, ContDiffAt ℝ 1 field site) (testReg : ContDiff ℝ ∞ test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) (index : Fin 2) :
    Integrable (tangent (test * field) index) ∧ (∫ site in domain, tangent (test * field) index site) = 0 := by
  have productReg : ContDiff ℝ 1 (test * field) := contDiff_iff_contDiffAt.mpr fun site => by
    by_cases member : site ∈ domain
    · exact ((testReg.of_le (by simp)).contDiffAt).mul (reg site member)
    · have zero := notMem_tsupport_iff_eventuallyEq.mp (fun h => member (inside h))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [zero] with loc eqn; simp [eqn]
  have supported : tsupport (test * field) ⊆ tsupport test := tsupport_mul_subset_left
  have productCompact : HasCompactSupport (test * field) := compact.of_isClosed_subset (isClosed_tsupport _) supported
  have finite := ((productReg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := axis index))).integrable_of_hasCompactSupport
    (productCompact.fderiv_apply (𝕜 := ℝ) (axis index)) (μ := volume)
  have vanish := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := axis index) (f := fun _ : Plane => (1 : ℝ))
    (g := test * field) (by simp) (by simpa using finite) (by
      have productFinite : Integrable (test * field) (volume : Measure Plane) := productReg.continuous.integrable_of_hasCompactSupport productCompact
      simpa only [one_mul] using productFinite)
    (fun _ _ => differentiableAt_const _) (fun loc _ => productReg.differentiable one_ne_zero loc)
  refine ⟨finite, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun loc outside => ?_)]
  · simpa [tangent] using vanish
  · exact image_eq_zero_of_notMem_tsupport (f := tangent (test * field) index) (fun h => outside <|
      inside (supported (tsupport_fderiv_apply_subset ℝ (axis index) h)))

theorem tested_residual {domain : Set Plane} {field speed : Plane → Point} {density : Jet → ℝ}
    (opened : IsOpen domain) (reg : ∀ site ∈ domain, ContDiffAt ℝ 2 field site)
    (densityReg : ∀ site ∈ domain, ContDiffAt ℝ 2 density (jet field site))
    (speedReg : ∀ site ∈ domain, ContDiffAt ℝ 1 speed site)
    (tests : ∀ test : Plane → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ domain →
      (∫ site in domain, fderiv ℝ density (jet field site) (jet (test • speed) site)) = 0) :
    ∀ site ∈ domain, residual density field site (speed site) = 0 := by
  let value := fun site => residual density field site (speed site)
  have valueCont : ContinuousOn value domain := fun loc member =>
    ((residual_continuousAt (reg loc member) (densityReg loc member)).clm_apply (speedReg loc member).continuousAt).continuousWithinAt
  have zero := opened.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (valueCont.locallyIntegrableOn opened.measurableSet) (by
    intro test smooth compact inside
    let flux := fun slot loc => coefficient density field slot loc (speed loc)
    have fluxReg (slot loc) (member : loc ∈ domain) : ContDiffAt ℝ 1 (flux slot) loc :=
      (coefficient_regular (reg loc member) (densityReg loc member) slot).clm_apply (speedReg loc member)
    have first := localized_derivative (fluxReg firstIn) smooth compact inside 0
    have second := localized_derivative (fluxReg secondIn) smooth compact inside 1
    have prodCont : Continuous (test • value) := continuous_iff_continuousAt.mpr fun loc => by
      by_cases member : loc ∈ domain
      · exact smooth.continuous.continuousAt.smul (valueCont.continuousAt (opened.mem_nhds member))
      · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => member (inside h))] with next eqn; simp [eqn]
    have finite : Integrable (test • value) (volume : Measure Plane) := prodCont.integrable_of_hasCompactSupport compact.smul_right
    have expand (slot) : (fun loc => coefficient density field slot loc ((test • speed) loc)) = test * flux slot := by
      funext loc; simp [flux, smul_eq_mul]
    have same : (∫ site in domain, fderiv ℝ density (jet field site) (jet (test • speed) site)) =
        ∫ site in domain, (test • value) site + tangent (test * flux firstIn) 0 site + tangent (test * flux secondIn) 1 site := by
      apply setIntegral_congr_fun opened.measurableSet
      intro loc member
      dsimp only
      rw [rate_divergence (reg loc member) (densityReg loc member) ((smooth.differentiable (by simp) loc).smul ((speedReg loc member).differentiableAt one_ne_zero)), expand, expand]
      simp [value]
    rw [tests test smooth compact inside] at same
    change 0 = ∫ site in domain, (test • value + tangent (test * flux firstIn) 0) site + tangent (test * flux secondIn) 1 site at same
    rw [integral_add (finite.integrableOn.add first.1.integrableOn) second.1.integrableOn, second.2, add_zero] at same
    change 0 = ∫ site in domain, (test • value) site + tangent (test * flux firstIn) 0 site at same
    rw [integral_add finite.integrableOn first.1.integrableOn, first.2, add_zero] at same
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain) (fun loc outside => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => outside (inside h)), zero_smul])]
    exact same.symm)
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' opened.measurableSet).2 zero) opened valueCont continuousOn_const

end Cartan.PlaneParametricEulerEquation
