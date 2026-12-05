import Cartan.Spec.schauder_patch_weak_to_chart_equation
import Cartan.Lib.PhysicalJetWeakEquation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.Proof

open DivergenceJets PhysicalSchauderAtlas PhysicalSchauderVariation

private theorem densityFiberRegular {dim : ℕ} {energy : Jet dim → ℝ} {jet : Jet dim}
    (regular : ContDiffAt ℝ 2 energy jet) :
    ContDiffAt ℝ 1 (fun arg : Jet dim =>
      gradient (fun slope => energy (arg.1, arg.2.1, slope)) arg.2.2) jet ∧
    ContDiffAt ℝ 1 (fun arg : Jet dim =>
      deriv (fun height => energy (arg.1, height, arg.2.2)) arg.2.1) jet := by
  have slopeJoint : ContDiffAt ℝ 2 (Function.uncurry (fun (arg : Jet dim) (slope : Vec dim) =>
      energy (arg.1, arg.2.1, slope))) (jet, jet.2.2) :=
    regular.comp (jet, jet.2.2) (f := fun pair : Jet dim × Vec dim =>
      (pair.1.1, pair.1.2.1, pair.2)) (by fun_prop)
  have heightJoint : ContDiffAt ℝ 2 (Function.uncurry (fun (arg : Jet dim) (height : ℝ) =>
      energy (arg.1, height, arg.2.2))) (jet, jet.2.1) :=
    regular.comp (jet, jet.2.1) (f := fun pair : Jet dim × ℝ =>
      (pair.1.1, pair.2, pair.1.2.2)) (by fun_prop)
  constructor
  · apply (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp jet
    exact slopeJoint.fderiv (g := fun arg : Jet dim => arg.2.2) (by fun_prop) (by decide)
  · exact (heightJoint.fderiv (g := fun arg : Jet dim => arg.2.1) (m := 1)
      (by fun_prop) (by decide)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem eqOn_divergence_of_testPairing {dim : ℕ} {domain : Set (Vec dim)}
    {field : Vec dim → Vec dim} {rhs : Vec dim → ℝ} (openDomain : IsOpen domain)
    (fieldReg : ContDiffOn ℝ 1 field domain) (rhsCont : ContinuousOn rhs domain)
    (weak : ∀ test : Vec dim → ℝ, ContDiff ℝ 2 test → HasCompactSupport test →
      tsupport test ⊆ domain →
      (∫ point in domain, rhs point * test point + fderiv ℝ test point (field point)) = 0) :
    EqOn (fieldDivergence field) rhs domain := by
  have divCont : ContinuousOn (fieldDivergence field) domain := by
    apply continuousOn_finsetSum
    intro index _ point member
    apply ContinuousAt.continuousWithinAt
    exact (EuclideanSpace.proj index (𝕜 := ℝ)).continuous.continuousAt.comp
      (((fieldReg.contDiffAt (openDomain.mem_nhds member)).continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const (y := axis index)))
  have vanish : ∀ᵐ point ∂(volume : Measure (Vec dim)), point ∈ domain →
      rhs point - fieldDivergence field point = 0 := by
    apply openDomain.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((rhsCont.sub divCont).locallyIntegrableOn openDomain.measurableSet)
    intro test smooth compact inside
    have testReg : ContDiff ℝ 1 test := smooth.of_le (by simp)
    have intSource := (integrable_mul_local_test rhsCont testReg.continuous compact inside).integrableOn
      (s := domain)
    have intDiv := (integrable_mul_local_test divCont testReg.continuous compact inside).integrableOn
      (s := domain)
    have intFlux : IntegrableOn (fun point => fderiv ℝ test point (field point)) domain := by
      apply Integrable.integrableOn
      apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport test)
      · exact ContinuousOn.integrableOn_compact compact
          ((testReg.continuous_fderiv one_ne_zero).continuousOn.clm_apply (fieldReg.continuousOn.mono inside))
      · intro point outside
        simp [fderiv_of_notMem_tsupport ℝ outside]
    have paired := weak test (smooth.of_le (by simp)) compact inside
    rw [integral_add intSource intFlux, fieldDivergence_weak openDomain fieldReg testReg compact inside] at paired
    calc
      (∫ point, test point • (rhs point - fieldDivergence field point)) =
          ∫ point in domain, test point • (rhs point - fieldDivergence field point) := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro point outside
            rw [image_eq_zero_of_notMem_tsupport (fun member => outside (inside member)), zero_smul]
      _ = ∫ point in domain, rhs point * test point - fieldDivergence field point * test point := by
            apply setIntegral_congr_fun openDomain.measurableSet
            intro point _
            simp only [smul_eq_mul]
            ring
      _ = 0 := by rw [integral_sub intSource intDiv]; linarith
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ openDomain divCont rhsCont
  apply (ae_restrict_iff' openDomain.measurableSet).2
  filter_upwards [vanish] with point atPoint member
  exact (sub_eq_zero.mp (atPoint member)).symm

theorem schauder_patch_weak_to_chart_equation : Cartan.Spec.schauder_patch_weak_to_chart_equation := by
  intro dim amb chart normal time graph domain openDomain densityReg graphReg height weak
  have stripOpen : IsOpen (jetStrip domain) :=
    (openDomain.preimage (continuous_fst (X := Vec dim) (Y := ℝ × Vec dim))).inter
      (isOpen_lt (show Continuous (fun arg : Jet dim => |arg.2.1|) by fun_prop) continuous_const)
  let field := flux chart normal time ∘ firstJet graph
  let rhs := source chart normal time ∘ firstJet graph
  have regular (point : Vec dim) (member : point ∈ domain) :
      ContDiffAt ℝ 1 field point ∧ ContDiffAt ℝ 1 rhs point := by
    have jetReg : ContDiffAt ℝ 1 (firstJet graph) point :=
      contDiffAt_firstJet (graphReg.contDiffAt (openDomain.mem_nhds member))
    have zeroReg : ContDiffAt ℝ 1 (fun pos : Vec dim => (pos, (0 : ℝ), (0 : Vec dim))) point := by
      fun_prop
    have current : firstJet graph point ∈ jetStrip domain := ⟨member, height point member⟩
    have base : (point, (0 : ℝ), (0 : Vec dim)) ∈ jetStrip domain := ⟨member, by norm_num⟩
    obtain ⟨slope, heightDeriv⟩ := densityFiberRegular
      (densityReg.contDiffAt (stripOpen.mem_nhds current))
    obtain ⟨zeroSlope, zeroHeight⟩ := densityFiberRegular
      (densityReg.contDiffAt (stripOpen.mem_nhds base))
    have weightedSlope := (contDiffAt_const (c := 1 - time)).smul (zeroSlope.comp point zeroReg)
    have weightedHeight := (contDiffAt_const (c := 1 - time)).mul (zeroHeight.comp point zeroReg)
    exact ⟨(slope.comp point jetReg).sub weightedSlope, (heightDeriv.comp point jetReg).sub weightedHeight⟩
  have fieldReg : ContDiffOn ℝ 1 field domain := fun point member =>
    (regular point member).1.contDiffWithinAt
  have rhsCont : ContinuousOn rhs domain := fun point member =>
    (regular point member).2.continuousAt.continuousWithinAt
  have equal := eqOn_divergence_of_testPairing openDomain fieldReg rhsCont weak
  intro point member
  exact (divergence_eq_fieldDivergence ((regular point member).1.differentiableAt one_ne_zero)).trans
    (equal member)

end Cartan.Proof
