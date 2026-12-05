import Cartan.Lib.PhysicalJetWeakEquation
import Cartan.Lib.ScalarElliptic.Schauder.Elliptic.LegendreSystemHigherRegularity

noncomputable section

open InnerProductSpace MeasureTheory Set
open scoped ContDiff Topology

namespace Cartan.DivergenceJets

variable {dim : ℕ}

def scalarLine : ℝ ≃ₗᵢ[ℝ] Space 1 where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toLinearEquiv
  norm_map' value := by
    have sq := EuclideanSpace.real_norm_sq_eq ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm value)
    simp only [Fin.sum_univ_one, PiLp.equivOfUnique_symm_apply, PiLp.toLp_apply] at sq
    change ‖(PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm value‖ ^ 2 = value ^ 2 at sq
    change ‖(PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm value‖ = ‖value‖
    rw [Real.norm_eq_abs]
    nlinarith [norm_nonneg ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm value),
      sq_abs value, abs_nonneg value]

abbrev LineJet (dim : ℕ) := Space dim →L[ℝ] Space 1

def lineGradient : LineJet dim →L[ℝ] Space dim :=
  (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (scalarLine.symm.toLinearIsometry.toContinuousLinearMap.postcomp (Space dim))

theorem norm_lineGradient (form : LineJet dim) : ‖lineGradient form‖ = ‖form‖ := by
  change ‖(toDual ℝ (Space dim)).symm (scalarLine.symm.toLinearIsometry.toContinuousLinearMap.comp form)‖ = _
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_toContinuousLinearMap_comp]

def principalPair (principal : Space dim →L[ℝ] Space dim) : LineJet dim →L[ℝ] LineJet dim →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (principal.comp lineGradient) lineGradient

def forcingPair (forcing : Space dim) : LineJet dim →L[ℝ] ℝ := (innerSL ℝ forcing).comp lineGradient

theorem lineGradient_encode {value : Space dim → ℝ} {pos : Space dim} (reg : DifferentiableAt ℝ value pos) :
    lineGradient (fderiv ℝ (scalarLine ∘ value) pos) = gradient value pos := by
  have encode := scalarLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp pos reg.hasFDerivAt
  rw [show fderiv ℝ (scalarLine ∘ value) pos = _ from encode.fderiv]
  apply congrArg ((toDual ℝ (Space dim)).symm)
  ext vec
  exact scalarLine.symm_apply_apply _

theorem lineGradient_decode {test : Space dim → Space 1} {pos : Space dim} (reg : DifferentiableAt ℝ test pos) :
    lineGradient (fderiv ℝ test pos) = gradient (scalarLine.symm ∘ test) pos := by
  have decode := scalarLine.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp pos reg.hasFDerivAt
  unfold gradient
  rw [show fderiv ℝ (scalarLine.symm ∘ test) pos = _ from decode.fderiv]
  rfl

theorem testPair_integrableOn {domain : Set (Space dim)} {field : Space dim → Space dim} {test : Space dim → ℝ}
    (fieldCont : ContinuousOn field domain) (testReg : ContDiff ℝ 1 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) :
    IntegrableOn (fun pos => fderiv ℝ test pos (field pos)) domain := by
  apply Integrable.integrableOn
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport test)
  · exact ContinuousOn.integrableOn_compact compact
      ((testReg.continuous_fderiv one_ne_zero).continuousOn.clm_apply (fieldCont.mono inside))
  · intro pos outside
    rw [fderiv_of_notMem_tsupport ℝ outside, ContinuousLinearMap.zero_apply]

theorem scalar_system_weak {domain : Set (Space dim)} {principal : Space dim → Space dim →L[ℝ] Space dim}
    {value : Space dim → ℝ} {forcing : Space dim → Space dim}
    (reg : ∀ pos ∈ domain, DifferentiableAt ℝ value pos)
    (principalCont : ContinuousOn (fun pos => principal pos (gradient value pos)) domain)
    (forcingCont : ContinuousOn forcing domain)
    (weak : ∀ test : Space dim → ℝ, ContDiff ℝ 1 test → HasCompactSupport test → tsupport test ⊆ domain →
      (∫ pos in domain, fderiv ℝ test pos (principal pos (gradient value pos) - forcing pos)) = 0)
    (openDomain : IsOpen domain) (test : Space dim → Space 1) (testReg : ContDiff ℝ 1 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ domain) :
    (∫ pos in domain, principalPair (principal pos) (fderiv ℝ (scalarLine ∘ value) pos) (fderiv ℝ test pos)) =
      ∫ pos in domain, forcingPair (forcing pos) (fderiv ℝ test pos) := by
  let probe := scalarLine.symm ∘ test
  have probeReg : ContDiff ℝ 1 probe := scalarLine.symm.toContinuousLinearEquiv.contDiff.comp testReg
  have probeCompact : HasCompactSupport probe := compact.comp_left scalarLine.symm.map_zero
  have probeInside : tsupport probe ⊆ domain := (tsupport_comp_subset scalarLine.symm.map_zero test).trans inside
  have leftInt := testPair_integrableOn principalCont probeReg probeCompact probeInside
  have rightInt := testPair_integrableOn forcingCont probeReg probeCompact probeInside
  have integral := weak probe probeReg probeCompact probeInside
  simp_rw [map_sub] at integral
  rw [integral_sub leftInt rightInt, sub_eq_zero] at integral
  calc
    _ = ∫ pos in domain, fderiv ℝ probe pos (principal pos (gradient value pos)) := by
      apply setIntegral_congr_fun openDomain.measurableSet
      intro pos member
      change inner ℝ (principal pos (lineGradient (fderiv ℝ (scalarLine ∘ value) pos)))
        (lineGradient (fderiv ℝ test pos)) = _
      rw [lineGradient_encode (reg pos member), lineGradient_decode (testReg.differentiable one_ne_zero pos),
        real_inner_comm, inner_gradient_left]
    _ = _ := integral.trans <| setIntegral_congr_fun openDomain.measurableSet (fun pos _ => by
      change fderiv ℝ probe pos (forcing pos) = inner ℝ (forcing pos) (lineGradient (fderiv ℝ test pos))
      rw [lineGradient_decode (testReg.differentiable one_ne_zero pos), real_inner_comm, inner_gradient_left])

end Cartan.DivergenceJets
