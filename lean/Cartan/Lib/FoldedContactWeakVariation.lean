import Cartan.Lib.FoldedGatedEnergyIntegrability

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedContactWeakVariation

open Folded SharpContinuation FoldedEnergyTesting FoldedPrescribedVolumePairing FoldedCenterPreparation
open FoldedGatedEnergyIntegrability

abbrev Jet := ℝ × ℝ × ℝ

def jetAt (field : Field ℝ) (site : ℝ × ℝ) : Jet :=
  (field site.1 site.2, derivAxis 0 field site.1 site.2, derivAxis 1 field site.1 site.2)

def density (points : Field (Vec 3)) (param : ℝ) (site : ℝ × ℝ) (jet : Jet) : ℝ :=
  contactDensity points param site.1 site.2 jet.1 jet.2.1 jet.2.2

def direct (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) (site : ℝ × ℝ) : ℝ :=
  let jet := jetAt height site
  deriv (fun arg => density points param site (arg,jet.2)) jet.1

def timeFlux (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) (site : ℝ × ℝ) : ℝ :=
  let jet := jetAt height site
  deriv (fun arg => density points param site (jet.1,arg,jet.2.2)) jet.2.1

def angularFlux (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) (site : ℝ × ℝ) : ℝ :=
  let jet := jetAt height site
  deriv (fun arg => density points param site (jet.1,jet.2.1,arg)) jet.2.2

structure Regular (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) : Prop where
  jet : ∀ site ∈ chamber, DifferentiableAt ℝ (density points param site) (jetAt height site)
  direct : ContinuousOn (FoldedContactWeakVariation.direct points param height) chamber
  time : ContDiffOn ℝ 1 (timeFlux points param height) chamber
  angle : ContDiffOn ℝ 1 (angularFlux points param height) chamber

private theorem line_derivative {lag : Jet → ℝ} {value : Jet} (regular : DifferentiableAt ℝ lag value) (vel : Jet) :
    deriv (fun amp => lag (value.1 + amp * vel.1, value.2.1 + amp * vel.2.1, value.2.2 + amp * vel.2.2)) 0 =
      deriv (fun arg => lag (arg,value.2)) value.1 * vel.1 +
      deriv (fun arg => lag (value.1,arg,value.2.2)) value.2.1 * vel.2.1 +
      deriv (fun arg => lag (value.1,value.2.1,arg)) value.2.2 * vel.2.2 := by
  let sim := fderiv ℝ lag value
  have along (height rate : ℝ) : HasDerivAt (fun amp : ℝ => height + amp * rate) rate 0 := by
    simpa only [one_mul, id_eq] using (((hasDerivAt_id (0 : ℝ)).mul_const rate).const_add height)
  have line := (along value.1 vel.1).prodMk ((along value.2.1 vel.2.1).prodMk (along value.2.2 vel.2.2))
  have atZero : (value.1 + 0 * vel.1, value.2.1 + 0 * vel.2.1, value.2.2 + 0 * vel.2.2) = value := by simp
  have diff := regular.hasFDerivAt
  have main := (atZero.symm ▸ diff).comp_hasDerivAt 0 line
  have first := diff.comp_hasDerivAt value.1 ((hasDerivAt_id value.1).prodMk (hasDerivAt_const value.1 value.2))
  have second := diff.comp_hasDerivAt value.2.1 ((hasDerivAt_const value.2.1 value.1).prodMk
    ((hasDerivAt_id value.2.1).prodMk (hasDerivAt_const value.2.1 value.2.2)))
  have third := diff.comp_hasDerivAt value.2.2 ((hasDerivAt_const value.2.2 value.1).prodMk
    ((hasDerivAt_const value.2.2 value.2.1).prodMk (hasDerivAt_id value.2.2)))
  have firstEq : deriv (fun arg => lag (arg,value.2)) value.1 = sim (1,0,0) := first.deriv
  have secondEq : deriv (fun arg => lag (value.1,arg,value.2.2)) value.2.1 = sim (0,1,0) := second.deriv
  have thirdEq : deriv (fun arg => lag (value.1,value.2.1,arg)) value.2.2 = sim (0,0,1) := third.deriv
  have mainEq : deriv (fun amp => lag (value.1 + amp * vel.1, value.2.1 + amp * vel.2.1, value.2.2 + amp * vel.2.2)) 0 = sim vel := by
    simpa only [Function.comp_def, zero_mul, add_zero] using main.deriv
  rw [mainEq, firstEq, secondEq, thirdEq]
  have expand : vel = vel.1 • (1,0,0) + vel.2.1 • (0,1,0) + vel.2.2 • (0,0,1) := by ext <;> simp
  change sim vel = sim (1,0,0) * vel.1 + sim (0,1,0) * vel.2.1 + sim (0,0,1) * vel.2.2
  calc
    sim vel = sim (vel.1 • (1,0,0) + vel.2.1 • (0,1,0) + vel.2.2 • (0,0,1)) := congrArg sim expand
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]; ring

private theorem compact_pairing {field test : ℝ × ℝ → ℝ} (cont : ContinuousOn field chamber) (smooth : Continuous test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ chamber) :
    Integrable (fun site => field site * test site) :=
  ((cont.mono inside).mul smooth.continuousOn |>.integrableOn_compact compact).integrable_of_forall_notMem_eq_zero
    (fun site outside => by change field site * test site = 0; rw [image_eq_zero_of_notMem_tsupport outside, mul_zero])

private theorem test_zero {test : chamberTests} {site : ℝ × ℝ} (outside : site ∉ chamber) (vel : ℝ × ℝ) :
    test.val site = 0 ∧ fderiv ℝ test.val site vel = 0 := by
  have off := fun h => outside ((CylinderChamberDensity.test_properties test).2.2 h)
  have germ := notMem_tsupport_iff_eventuallyEq.mp off
  exact ⟨germ.eq_of_nhds, by rw [germ.fderiv_eq]; simp⟩

private theorem local_ibp {field : ℝ × ℝ → ℝ} (smooth : ContDiffOn ℝ 1 field chamber)
    (test : chamberTests) (vel : ℝ × ℝ) :
    let fieldRate := fun site => fderiv ℝ field site vel
    let testRate := fun site => fderiv ℝ test.val site vel
    Integrable (fun site => field site * testRate site) stripMeasure ∧
      Integrable (fun site => fieldRate site * test.val site) stripMeasure ∧
      (∫ site, field site * testRate site ∂stripMeasure) = -∫ site, fieldRate site * test.val site ∂stripMeasure := by
  obtain ⟨regular, compact, support⟩ := CylinderChamberDensity.test_properties test
  have openChamber : IsOpen chamber := isOpen_univ.prod isOpen_Ioo
  have testReg := regular.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have rateReg : ContinuousOn (fun site => fderiv ℝ field site vel) chamber := fun site member =>
    (((smooth.contDiffAt (openChamber.mem_nhds member)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have lhs := compact_pairing smooth.continuousOn ((testReg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (compact.fderiv_apply (𝕜 := ℝ) vel) ((tsupport_fderiv_apply_subset ℝ vel).trans support)
  have rhs := compact_pairing rateReg regular.continuous compact support
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable rhs lhs (compact_pairing smooth.continuousOn regular.continuous compact support)
    (fun site mem => (smooth.contDiffAt (openChamber.mem_nhds (support mem))).differentiableAt one_ne_zero)
    (fun site _ => testReg.differentiable one_ne_zero site)
  dsimp only
  rw [stripMeasure_eq]
  refine ⟨lhs.integrableOn, rhs.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun site outside => by rw [(test_zero outside vel).2, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun site outside => by rw [(test_zero outside vel).1, mul_zero])]
  exact ibp

theorem contactTrace_test_integral {param : ℝ} (positive : 0 < param) {sectionMap : Field (Vec 4)}
    (buffer : SectionBuffer sectionMap) {height : Field ℝ} (regular : Regular (sectionSlice sectionMap) param height)
    (test : chamberTests) :
    Integrable (fun site => sliceMass param sectionMap site * contactTrace (sectionSlice sectionMap) param height site.1 site.2 *
      test.val site) stripMeasure ∧ firstVariation param sectionMap height test = -∫ site, sliceMass param sectionMap site *
      contactTrace (sectionSlice sectionMap) param height site.1 site.2 * test.val site ∂stripMeasure := by
  let points := sectionSlice sectionMap
  let scalar := direct points param height
  let first := timeFlux points param height
  let second := angularFlux points param height
  let testX := CylinderChamberDensity.radialD test.val
  let testZ := CylinderChamberDensity.angularD test.val
  let source := fun site => scalar site * test.val site
  let fluxX := fun site => first site * testX site
  let fluxZ := fun site => second site * testZ site
  let rateX := fun site => fderiv ℝ first site (1, 0) * test.val site
  let rateZ := fun site => fderiv ℝ second site (0, 1) * test.val site
  let rhs := fun site => 3 * (rateX site + rateZ site - source site)
  let lhs := fun site => 3 * (source site + fluxX site + fluxZ site)
  have prop := CylinderChamberDensity.test_properties test
  have scalarInt : Integrable source stripMeasure :=
    (compact_pairing regular.direct prop.1.continuous prop.2.1 prop.2.2).mono_measure (stripMeasure_eq ▸ Measure.restrict_le_self)
  obtain ⟨intX, intDX, ibpX⟩ := local_ibp regular.time test (1,0)
  obtain ⟨intZ, intDZ, ibpZ⟩ := local_ibp regular.angle test (0,1)
  have intLeft : Integrable lhs stripMeasure := ((scalarInt.add intX).add intZ).const_mul 3
  change Integrable fluxX stripMeasure at intX
  change Integrable fluxZ stripMeasure at intZ
  change Integrable rateX stripMeasure at intDX
  change Integrable rateZ stripMeasure at intDZ
  change (∫ site, fluxX site ∂stripMeasure) = -∫ site, rateX site ∂stripMeasure at ibpX
  change (∫ site, fluxZ site ∂stripMeasure) = -∫ site, rateZ site ∂stripMeasure at ibpZ
  have weakBalance : (∫ site, lhs site ∂stripMeasure) = -∫ site, rhs site ∂stripMeasure := by
    have leftSplit := integral_add (scalarInt.add intX) intZ
    have rightSplit := integral_sub (intDX.add intDZ) scalarInt
    simp only [Pi.add_apply] at leftSplit rightSplit
    dsimp only [lhs, rhs]
    rw [integral_const_mul, integral_const_mul, leftSplit, rightSplit, integral_add scalarInt intX,
      integral_add intDX intDZ, ibpX, ibpZ]; ring
  have normalized : firstVariation param sectionMap height test = ∫ site, lhs site ∂stripMeasure := by
    rw [stripMeasure, integral_prod _ intLeft]
    apply integral_congr_ae
    filter_upwards with time
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6),
      ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro label inside
    let site := (time,label)
    have dx := (CylinderChamberDensity.radial_hasDerivAt test time label).deriv
    have dz := (CylinderChamberDensity.angular_hasDerivAt test time label).deriv
    have lin := line_derivative (regular.jet site ⟨mem_univ _, inside⟩) (jetAt (testField test) site)
    apply congrArg (fun arg : ℝ => 3 * arg)
    apply lin.trans
    change scalar site * test.val site + first site * derivAxis 0 (testField test) time label +
      second site * derivAxis 1 (testField test) time label = source site + fluxX site + fluxZ site
    rw [show derivAxis 0 (testField test) time label = testX site from dx,
      show derivAxis 1 (testField test) time label = testZ site from dz]
  have rhsInt : Integrable rhs stripMeasure := ((intDX.add intDZ).sub scalarInt).const_mul 3
  suffices pointEq : rhs =ᵐ[stripMeasure] fun site => sliceMass param sectionMap site *
      contactTrace points param height site.1 site.2 * test.val site by
    exact ⟨rhsInt.congr pointEq, normalized.trans (weakBalance.trans (congrArg Neg.neg (integral_congr_ae pointEq)))⟩
  filter_upwards [ae_interior] with site inside
  have member : site ∈ chamber := ⟨mem_univ _,inside⟩
  have domain : IsOpen chamber := isOpen_univ.prod isOpen_Ioo
  have xDiff := (regular.time.contDiffAt (domain.mem_nhds member)).differentiableAt one_ne_zero
  have zDiff := (regular.angle.contDiffAt (domain.mem_nhds member)).differentiableAt one_ne_zero
  have dx := (xDiff.hasFDerivAt.comp_hasDerivAt site.1 ((hasDerivAt_id site.1).prodMk (hasDerivAt_const site.1 site.2))).deriv
  have dz := (zDiff.hasFDerivAt.comp_hasDerivAt site.2 ((hasDerivAt_const site.2 site.1).prodMk (hasDerivAt_id site.2))).deriv
  let mul := timeWeight param site.1 / timeRate param site.1
  let cosine := Real.cos (3 * site.2)
  let jac := (measureSlice points param site.1 site.2).jac
  have wPos : 0 < mul := div_pos (CylinderTailWeight.weight_pos positive.le _)
    (zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one positive.le _))
  have cPos : 0 < cosine := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
  have jPos := FoldedBufferedEnergyMass.jac_positive buffer param site.1 inside
  have traceEq : contactTrace points param height site.1 site.2 =
      (fderiv ℝ first site (1,0) + fderiv ℝ second site (0,1) - scalar site) / (mul * cosine * jac) := by
    change (deriv (fun arg => first (arg,site.2)) site.1 + deriv (fun arg => second (site.1,arg)) site.2 - scalar site) / _ = _
    rw [show deriv (fun arg => first (arg,site.2)) site.1 = _ from dx, show deriv (fun arg => second (site.1,arg)) site.2 = _ from dz]
  rw [traceEq]
  change 3 * (fderiv ℝ first site (1,0) * test.val site + fderiv ℝ second site (0,1) * test.val site - scalar site * test.val site) =
    mul * (3 * cosine) * jac * ((_ + _ - _) / (mul * cosine * jac)) * test.val site
  field_simp [wPos.ne', cPos.ne', show jac ≠ 0 from jPos.ne']

end Cartan.FoldedContactWeakVariation
