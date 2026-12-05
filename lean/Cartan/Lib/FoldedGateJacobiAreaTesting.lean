import Cartan.Lib.FoldedGateJacobiAreaState
import Cartan.Lib.CompactParameterHessian

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedGateJacobiAreaTesting

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactJetIntegration FoldedContactTestIntegral
open FoldedGateJacobiJets FoldedGateJacobiFiber FoldedGateJacobiAreaState FoldedEnergyTesting FoldedGateJacobiTesting

theorem chamber_support (test : chamberTests) {field value : Site → ℝ}
    (finite : IntegrableOn value (tsupport test.val)) (same : EqOn field value (tsupport test.val))
    (outside : ∀ site ∈ strip, site ∉ tsupport test.val → field site = 0) :
    chamber field = ∫ site in tsupport test.val, value site := by
  let support := tsupport test.val
  have closed := (isClosed_tsupport test.val).measurableSet
  have incl := (CylinderChamberDensity.test_properties test).2.2
  have indicatorInt : Integrable (support.indicator value) := (integrable_indicator_iff closed).2 finite
  have onStrip : Integrable (support.indicator value) CylinderTestJets.stripMeasure := by
    rw [CylinderTestJets.stripMeasure_eq]; exact indicatorInt.integrableOn
  calc
    _ = chamber (support.indicator value) := by
      apply FoldedContactShiftEnergy.chamber_congr
      intro site inside
      by_cases member : site ∈ support
      · rw [indicator_of_mem member]; exact same member
      · rw [indicator_of_notMem member]; exact outside site inside member
    _ = _ := by
      rw [chamber_eq onStrip, CylinderTestJets.stripMeasure_eq,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun site bad => indicator_of_notMem (fun member => bad (incl member)) _),
        integral_indicator closed]

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height speed : Field ℝ}

def mixedTerm (param : ℝ) (sectionMap : Field (Vec 4)) (height speed : Field ℝ) (test : chamberTests) (site : Site) :=
  let points := sectionSlice sectionMap
  weight points param site * hessian (coefficients points param site) (state points param height site)
    (state points param speed site) (state points param (testField test) site)

theorem mixed_formula (hp : 0 < param) (regular : Regular (sectionSlice sectionMap)) (smooth : ChamberSmooth height)
    (speedSmooth : ChamberSmooth speed) (test : chamberTests)
    (positive : ∀ site ∈ strip, ∀ index, 0 < Real.cos (height site.1 site.2) -
      (measureSlice (sectionSlice sectionMap) param site.1 site.2).curv index * Real.sin (height site.1 site.2)) :
    HasDerivAt (fun amp : ℝ => firstVariation param sectionMap (height + amp • speed) test)
      (∫ site in tsupport test.val, mixedTerm param sectionMap height speed test site) 0 := by
  let points := sectionSlice sectionMap
  let support := tsupport test.val
  let coeff := coefficients points param
  let base := state points param height
  let ray := state points param speed
  let probe := state points param (testField test)
  let along (arg : ℝ × Site) := base arg.2 + arg.1 • ray arg.2
  let first (arg : ℝ × Site) := weight points param arg.2 * FoldedGateJacobiFiber.gradient (coeff arg.2) (along arg) (probe arg.2)
  let second (arg : ℝ × Site) := weight points param arg.2 * hessian (coeff arg.2) (along arg) (ray arg.2) (probe arg.2)
  obtain ⟨testReg, compact, incl⟩ := CylinderChamberDensity.test_properties test
  have testSmooth : ChamberSmooth (testField test) := testReg.contDiffOn
  have alongCont (arg : ℝ × Site) (inside : arg.2 ∈ strip) : ContinuousAt along arg :=
    ((state_cont hp.le regular smooth inside).comp continuousAt_snd).add
      (continuousAt_fst.smul ((state_cont hp.le regular speedSmooth inside).comp continuousAt_snd))
  let angle (arg : ℝ × Site) := height arg.2.1 arg.2.2 + arg.1 * speed arg.2.1 arg.2.2
  have gate : ∀ᶠ amp in 𝓝 (0 : ℝ), ∀ site ∈ support, ∀ index,
      0 < Real.cos (angle (amp,site)) - (coeff site).1 index * Real.sin (angle (amp,site)) := by
    apply compact.eventually_forall_of_forall_eventually
    intro site member
    rw [eventually_all]; intro index
    let origin := ((0 : ℝ),site)
    have inside := incl member
    have baseCoeff : ContinuousAt coeff site := coefficients_cont hp.le regular inside
    have jointCoeff : ContinuousAt (fun arg : ℝ × Site => coeff arg.2) origin :=
      ContinuousAt.comp (g := coeff) (f := Prod.snd) baseCoeff (continuousAt_snd (p := origin))
    have coeffCont : ContinuousAt (fun arg : ℝ × Site => (coeff arg.2).1 index) origin :=
      (continuous_apply index).continuousAt.comp (f := fun arg : ℝ × Site => (coeff arg.2).1) jointCoeff.fst
    have ac : ContinuousAt angle origin := (PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp (alongCont origin inside)
    have good := positive site inside index
    exact ((Real.continuous_cos.continuousAt.comp ac).sub (coeffCont.mul (Real.continuous_sin.continuousAt.comp ac))).eventually_const_lt
      (by simpa [origin, angle, coeff, coefficients, params, dataAt, points] using good)
  obtain ⟨times, ⟨near, compactTime⟩, valid⟩ := (compact_basis_nhds (0 : ℝ)).mem_iff.mp gate
  have region {arg : ℝ × Site} (member : arg ∈ times ×ˢ support) : regularAt (coeff arg.2) (along arg) := (valid member.1 arg.2 member.2 0).ne'
  have jets {arg : ℝ × Site} (member : arg ∈ times ×ˢ support) : ContinuousAt (fun loc : ℝ × Site => (coeff loc.2, along loc)) arg :=
    ((coefficients_cont hp.le regular (incl member.2)).comp continuousAt_snd).prodMk (alongCont arg (incl member.2))
  have firstCont : ContinuousOn first (times ×ˢ support) := by
    intro arg member
    have inside := incl member.2
    exact (((weight_cont hp.le regular inside).comp continuousAt_snd).mul
      (((gradient_smooth (region member)).continuousAt.comp (f := fun loc : ℝ × Site => (coeff loc.2, along loc)) (jets member)).clm_apply
        ((state_cont hp.le regular testSmooth inside).comp continuousAt_snd))).continuousWithinAt
  have secondCont : ContinuousOn second (times ×ˢ support) := by
    intro arg member
    have inside := incl member.2
    exact (((weight_cont hp.le regular inside).comp continuousAt_snd).mul
      ((((hessian_smooth (region member)).continuousAt.comp (f := fun loc : ℝ × Site => (coeff loc.2, along loc)) (jets member)).clm_apply
        ((state_cont hp.le regular speedSmooth inside).comp continuousAt_snd)).clm_apply
        ((state_cont hp.le regular testSmooth inside).comp continuousAt_snd))).continuousWithinAt
  have derivative := Variation.hasDerivAt_setIntegral_compact (measure := (volume : Measure Site)) compactTime compact near
    firstCont secondCont (fun amp ha site hs => (line_second (base := base site) (ray := ray site) (probe site)
      (amp := amp) (region (arg := (amp, site)) ⟨ha,hs⟩)).const_mul (weight points param site))
  have integralEq (amp : ℝ) (ha : amp ∈ times) : firstVariation param sectionMap (height + amp • speed) test = ∫ site in support, first (amp,site) := by
    change chamber (partialDensity points param (height + amp • speed) (testField test)) = _
    apply chamber_support test
    · exact ContinuousOn.integrableOn_compact compact (firstCont.comp (Continuous.prodMk_right amp).continuousOn (fun _ hs => ⟨ha,hs⟩))
    · intro site member
      have eqn := FoldedGateJacobiAreaState.partial_eq (FoldedContactNormalizedHessian.contact_identity param points hp regular)
        (field := height + amp • speed) (testField test) (incl member) (valid ha site member)
      rw [state_affine hp.le regular smooth speedSmooth amp (incl member)] at eqn
      exact eqn
    · intro site _ outside; exact partial_zero test outside
  have applyZero : (fun site => second (0,site)) = mixedTerm param sectionMap height speed test := by
    funext site; simp only [second, along, zero_smul, add_zero]; rfl
  rw [applyZero] at derivative
  exact derivative.congr_of_eventuallyEq (Filter.mem_of_superset near fun amp ha => integralEq amp ha)

end Cartan.FoldedGateJacobiAreaTesting
