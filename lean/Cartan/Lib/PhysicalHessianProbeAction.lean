import Cartan.Lib.PhysicalHessianBallDensities
import Cartan.Lib.PhysicalHessianJetPairing
import Cartan.Lib.PhysicalHessianCompactProbeRate

noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

namespace Cartan.PhysicalHessianProbeAction

open DivergenceJets PhysicalSchauderAtlas PhysicalSchauderLinearJets PhysicalHessianEnergyCore
open PhysicalHessianBallDensities PhysicalHessianChartHolder PhysicalHessianCompactProbeRate
open PhysicalHessianJetPairing SchauderSupportedJetDerivative

variable {dim : ℕ}

private theorem product_regular {domain : Set (Vec dim)} (openDomain : IsOpen domain)
    {direction probe : Vec dim → ℝ} (directionReg : ContDiffOn ℝ 1 direction domain)
    (probeReg : ContDiff ℝ 1 probe) (inside : tsupport probe ⊆ domain) :
    ContDiff ℝ 1 (direction * probe) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  by_cases member : point ∈ domain
  · exact (directionReg.contDiffAt (openDomain.mem_nhds member)).mul probeReg.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport probe).isOpen_compl.mem_nhds (fun hp => member (inside hp))] with pos outside
    simp [Pi.mul_apply, image_eq_zero_of_notMem_tsupport outside]

private theorem mixed_integral {domain : Set (Vec dim)} (openDomain : IsOpen domain)
    {direction probe : Vec dim → ℝ} {field : Vec dim → Vec dim} (fieldReg : ContDiffOn ℝ 1 field domain)
    (directionReg : ContDiffOn ℝ 1 direction domain) (probeReg : ContDiff ℝ 1 probe)
    (compact : HasCompactSupport probe) (inside : tsupport probe ⊆ domain) :
    (∫ point in tsupport probe, fderiv ℝ (direction * probe) point (field point)) =
      -∫ point in tsupport probe, EllipticRegularity.fieldDivergence field point * (direction point * probe point) := by
  have productSupport : tsupport (direction * probe) ⊆ tsupport probe := tsupport_mul_subset_right
  have shrink {func : Vec dim → ℝ} (outside : ∀ point ∈ domain \ tsupport probe, func point = 0) :
      (∫ point in domain, func point) = ∫ point in tsupport probe, func point :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero openDomain.measurableSet inside outside
  have parts := fieldDivergence_weak openDomain fieldReg (product_regular openDomain directionReg probeReg inside)
    (compact.mul_left (f := direction)) (productSupport.trans inside)
  rw [shrink (func := fun point => fderiv ℝ (direction * probe) point (field point)) (fun point hp => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun mem => hp.2 (productSupport mem))]),
    shrink (func := fun point => DivergenceJets.fieldDivergence field point * (direction * probe) point)
      (fun point hp => by simp [image_eq_zero_of_notMem_tsupport hp.2])] at parts
  refine parts.trans (congrArg Neg.neg (setIntegral_congr_fun compact.measurableSet fun point member => ?_))
  rw [divergence_eq ((fieldReg.contDiffAt (openDomain.mem_nhds (inside member))).differentiableAt (by decide))]
  rfl

theorem action_eq_second_rate {integrand : Jet dim → ℝ} {graph direction probe : Vec dim → ℝ}
    {coeff : BallCoefficients dim} {factor massFactor shift : ℝ}
    (principalEq : coeff.principal = fun point => factor • principal integrand graph point)
    (potentialEq : coeff.potential = shiftedPotential integrand graph shift factor massFactor)
    (weightEq : coeff.weight = fun point => massFactor * volumeDensity integrand point)
    (integrandReg : ContDiffOn ℝ 2 integrand (openJets dim))
    (jetMem : MapsTo (firstJet graph) (ball dim 2) (openJets dim))
    (principalReg : ContinuousOn (principal integrand graph) (ball dim 2))
    (mixedReg : ContDiffOn ℝ 1 (mixed integrand graph) (ball dim 2))
    (verticalReg : ContinuousOn (vertical integrand graph) (ball dim 2))
    (directionReg : ContDiffOn ℝ 1 direction (ball dim 2)) (probeData : BallProbe probe) :
    coeff.action direction probe = factor * (∫ point in tsupport probe, secondRate integrand graph direction probe point) +
      shift * ballLoad (fun point => coeff.weight point * direction point) probe := by
  obtain ⟨probeReg, compact, inside⟩ := probeData
  let support := tsupport probe
  let domain := ball dim 2
  let middle := mixed integrand graph
  let test := direction * probe
  let main := fun point => ⟪principal integrand graph point (gradient direction point), gradient probe point⟫_ℝ +
    vertical integrand graph point * direction point * probe point
  let cross := fun point => fderiv ℝ test point (middle point)
  let divTerm := fun point => EllipticRegularity.fieldDivergence middle point * test point
  let mass := fun point => coeff.weight point * direction point * probe point
  have openDomain : IsOpen domain := Metric.isOpen_ball
  have openFiber : IsOpen (openJets dim) := Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)
  have testReg := product_regular openDomain directionReg (probeReg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) inside
  have gradC {func : Vec dim → ℝ} (reg : ContDiffOn ℝ 1 func domain) : ContinuousOn (gradient func) domain :=
    (toDual ℝ (Vec dim)).symm.continuous.comp_continuousOn (reg.continuousOn_fderiv_of_isOpen openDomain (by decide))
  have mainCont : ContinuousOn main domain := ((principalReg.clm_apply (gradC directionReg)).inner
    (gradC (probeReg.of_le (by simp)).contDiffOn)).add ((verticalReg.mul directionReg.continuousOn).mul probeReg.continuous.continuousOn)
  have crossCont : ContinuousOn cross domain := (testReg.continuous_fderiv (by decide)).continuousOn.clm_apply mixedReg.continuousOn
  have divCont : ContinuousOn divTerm domain := by
    have reg := mixedReg.continuousOn_fderiv_of_isOpen openDomain (by decide)
    have contraction : ContinuousOn (DivergenceJets.fieldDivergence middle) domain :=
      continuousOn_finsetSum _ fun index _ => (EuclideanSpace.proj index (𝕜 := ℝ)).continuous.comp_continuousOn
        (reg.clm_apply (continuousOn_const (c := axis index)))
    apply (contraction.mul testReg.continuous.continuousOn).congr
    intro point member
    change EllipticRegularity.fieldDivergence middle point * test point = DivergenceJets.fieldDivergence middle point * test point
    rw [divergence_eq ((mixedReg.contDiffAt (openDomain.mem_nhds member)).differentiableAt (by decide))]
  obtain ⟨_, _, _, massHolder⟩ := coeff.regular
  have massCont : ContinuousOn mass domain := (massHolder.regular.continuousOn.mul directionReg.continuousOn).mul
    probeReg.continuous.continuousOn
  have integral {func : Vec dim → ℝ} (reg : ContinuousOn func domain) : IntegrableOn func support :=
    (reg.mono inside).integrableOn_compact compact
  have shrink {func : Vec dim → ℝ} (outside : ∀ point ∈ domain \ support, func point = 0) :
      (∫ point in domain, func point) = ∫ point in support, func point :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero openDomain.measurableSet inside outside
  have parts : (∫ point in support, cross point) = -∫ point in support, divTerm point :=
    mixed_integral openDomain mixedReg directionReg (probeReg.of_le (by simp)) compact inside
  have rate : (∫ point in support, secondRate integrand graph direction probe point) =
      (∫ point in support, main point) + ∫ point in support, cross point := by
    rw [← integral_add (integral mainCont) (integral crossCont)]
    apply setIntegral_congr_fun compact.measurableSet
    intro point member
    have blocks := bilinear_blocks openFiber integrandReg (jetMem (inside member))
      (direction point) (probe point) (gradient direction point) (gradient probe point)
    have deriv := (((directionReg.contDiffAt (openDomain.mem_nhds (inside member))).differentiableAt (by decide)).hasFDerivAt.mul
      ((probeReg.differentiable (by simp) point).hasFDerivAt)).fderiv
    have crossEq : cross point = direction point * ⟪middle point, gradient probe point⟫_ℝ +
        probe point * ⟪middle point, gradient direction point⟫_ℝ := by
      dsimp only [cross, test]
      rw [deriv]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_right, conj_trivial]
    change secondRate integrand graph direction probe point = main point + cross point
    rw [crossEq]
    exact blocks.trans (by dsimp only [main, middle, PhysicalHessianBallDensities.principal, vertical, mixed]; ring)
  have load : ballLoad (fun point => coeff.weight point * direction point) probe = ∫ point in support, mass point :=
    shrink fun point hp => by simp [image_eq_zero_of_notMem_tsupport hp.2]
  rw [load, rate, parts]
  change (∫ point in domain, ⟪coeff.principal point (gradient direction point), gradient probe point⟫_ℝ +
    coeff.potential point * direction point * probe point) = _
  rw [shrink (fun point hp => by simp [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hp.2, image_eq_zero_of_notMem_tsupport hp.2])]
  calc
    _ = ∫ point in support, factor * (main point - divTerm point) + shift * mass point := by
      apply setIntegral_congr_fun compact.measurableSet
      intro point _
      simp only [principalEq, potentialEq, weightEq, smul_apply, real_inner_smul_left, main, divTerm, test,
        Pi.mul_apply, mass, shiftedPotential, middle]
      ring
    _ = _ := by
      have difference : IntegrableOn (fun point => main point - divTerm point) support := (integral mainCont).sub (integral divCont)
      rw [integral_add (difference.const_mul factor) ((integral massCont).const_mul shift),
        integral_const_mul, integral_const_mul, integral_sub (integral mainCont) (integral divCont), sub_eq_add_neg]

end Cartan.PhysicalHessianProbeAction
