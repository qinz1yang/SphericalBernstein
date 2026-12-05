import Cartan.Lib.FoldedGateCompactTestDerivative
import Cartan.Lib.FoldedEnergyTesting
import Cartan.Lib.PlaneParametricEulerEquation
import Cartan.Lib.CylinderInteriorPartialJets

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedContactEulerTesting

open Folded SharpContinuation FoldedContactTestIntegral FoldedEnergyTesting PlaneParametricEulerEquation

set_option maxHeartbeats 1400000

abbrev Site := ℝ × ℝ
abbrev ScalarJet := ℝ × ℝ × ℝ

def coordinates (field : Field ℝ) (site : Site) : ScalarJet :=
  (field site.1 site.2, derivAxis 0 field site.1 site.2, derivAxis 1 field site.1 site.2)

def lagrangian (points : Field (Vec 3)) (param : ℝ) (arg : Site × ScalarJet) : ℝ :=
  contactDensity points param arg.1.1 arg.1.2 arg.2.1 arg.2.2.1 arg.2.2.2

def momentum (lag : Site × ScalarJet → ℝ) (field : Field ℝ) (velocity : ScalarJet) (site : Site) :=
  fderiv ℝ lag (site, coordinates field site) (0, velocity)

def reference (points : Field (Vec 3)) (param : ℝ) (site : Site) :=
  timeWeight param site.1 / timeRate param site.1 * Real.cos (3 * site.2) * (measureSlice points param site.1 site.2).jac

def euler (lag : Site × ScalarJet → ℝ) (field : Field ℝ) (site : Site) :=
  momentum lag field (1, 0, 0) site - tangent (momentum lag field (0, 1, 0)) 0 site -
    tangent (momentum lag field (0, 0, 1)) 1 site

theorem coordinates_regular {field : Field ℝ} {site : Site} (smooth : ContDiffAt ℝ ∞ (uncurry field) site) :
    ContDiffAt ℝ ∞ (coordinates field) site :=
  smooth.prodMk ((CylinderInteriorPartialJets.axis_regular 0 (order := ∞) (by simpa using smooth)).prodMk
    (CylinderInteriorPartialJets.axis_regular 1 (order := ∞) (by simpa using smooth)))

theorem momentum_regular {lag : Site × ScalarJet → ℝ} {field : Field ℝ} {site : Site}
    (smooth : ContDiffAt ℝ ∞ (uncurry field) site) (lagSmooth : ContDiffAt ℝ ∞ lag (site, coordinates field site))
    (velocity : ScalarJet) : ContDiffAt ℝ ∞ (momentum lag field velocity) site :=
  ((lagSmooth.fderiv_right (m := ∞) (by simp)).comp site (contDiffAt_id.prodMk (coordinates_regular smooth))).clm_apply
    (contDiffAt_const (c := ((0 : Site), velocity)))

theorem coordinate_partials {lag : Site × ScalarJet → ℝ} {field : Field ℝ} {site : Site}
    (regular : DifferentiableAt ℝ lag (site, coordinates field site)) :
    let jet := coordinates field site
    deriv (fun arg => lag (site, arg, jet.2.1, jet.2.2)) jet.1 = momentum lag field (1, 0, 0) site ∧
    deriv (fun arg => lag (site, jet.1, arg, jet.2.2)) jet.2.1 = momentum lag field (0, 1, 0) site ∧
    deriv (fun arg => lag (site, jet.1, jet.2.1, arg)) jet.2.2 = momentum lag field (0, 0, 1) site := by
  let base := coordinates field site
  refine ⟨?_, ?_, ?_⟩
  · exact (regular.hasFDerivAt.comp_hasDerivAt base.1 ((hasDerivAt_const _ site).prodMk
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ base.2)))).deriv
  · exact (regular.hasFDerivAt.comp_hasDerivAt base.2.1 ((hasDerivAt_const _ site).prodMk
      ((hasDerivAt_const _ base.1).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ base.2.2))))).deriv
  · exact (regular.hasFDerivAt.comp_hasDerivAt base.2.2 ((hasDerivAt_const _ site).prodMk
      ((hasDerivAt_const _ base.1).prodMk ((hasDerivAt_const _ base.2.1).prodMk (hasDerivAt_id _))))).deriv

theorem contactTrace_eq {points : Field (Vec 3)} {param : ℝ} {field : Field ℝ} {site : Site}
    (smooth : ContDiffAt ℝ ∞ (uncurry field) site)
    (lagSmooth : ContDiffAt ℝ ∞ (lagrangian points param) (site, coordinates field site)) :
    contactTrace points param field site.1 site.2 = -euler (lagrangian points param) field site / reference points param site := by
  let lag := lagrangian points param
  let direct := momentum lag field (1, 0, 0)
  let radial := momentum lag field (0, 1, 0)
  let angular := momentum lag field (0, 0, 1)
  let rawX : Field ℝ := fun time label => deriv (fun arg => contactDensity points param time label
    (field time label) arg (derivAxis 1 field time label)) (derivAxis 0 field time label)
  let rawZ : Field ℝ := fun time label => deriv (fun arg => contactDensity points param time label
    (field time label) (derivAxis 0 field time label) arg) (derivAxis 1 field time label)
  have jetCont := (contDiffAt_id.prodMk (coordinates_regular smooth)).continuousAt
  have nearby : ∀ᶠ loc in 𝓝 site, ContDiffAt ℝ 1 lag (loc, coordinates field loc) :=
    jetCont ((lagSmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide))
  have sameX : uncurry rawX =ᶠ[𝓝 site] radial := nearby.mono fun loc hl =>
    (coordinate_partials (hl.differentiableAt one_ne_zero)).2.1
  have sameZ : uncurry rawZ =ᶠ[𝓝 site] angular := nearby.mono fun loc hl =>
    (coordinate_partials (hl.differentiableAt one_ne_zero)).2.2
  have derivativeX := (momentum_regular smooth lagSmooth (0,1,0)).differentiableAt (by simp)
  have derivativeZ := (momentum_regular smooth lagSmooth (0,0,1)).differentiableAt (by simp)
  have disX : derivAxis 0 rawX site.1 site.2 = tangent radial 0 site :=
    (PhysicalChamberJets.axis_eq_fderiv (derivativeX.congr_of_eventuallyEq sameX) 0).trans
      (congrArg (fun linear : Site →L[ℝ] ℝ => linear (PhysicalChamberJets.axis 0)) sameX.fderiv_eq)
  have disZ : derivAxis 1 rawZ site.1 site.2 = tangent angular 1 site :=
    (PhysicalChamberJets.axis_eq_fderiv (derivativeZ.congr_of_eventuallyEq sameZ) 1).trans
      (congrArg (fun linear : Site →L[ℝ] ℝ => linear (PhysicalChamberJets.axis 1)) sameZ.fderiv_eq)
  have disA := (coordinate_partials (lagSmooth.differentiableAt (by simp))).1
  change (derivAxis 0 rawX site.1 site.2 + derivAxis 1 rawZ site.1 site.2 - _) / _ = _
  rw [disX, disZ, show deriv (fun arg => contactDensity points param site.1 site.2 arg
    (derivAxis 0 field site.1 site.2) (derivAxis 1 field site.1 site.2)) (field site.1 site.2) = direct site from disA]
  change (_ + _ - _) / reference points param site = -(direct site - tangent radial 0 site - tangent angular 1 site) / _
  ring

theorem line_derivative {lag : Site × ScalarJet → ℝ} {field : Field ℝ} {site : Site}
    (regular : DifferentiableAt ℝ lag (site, coordinates field site)) (change : ScalarJet) :
    deriv (fun amp : ℝ => lag (site, coordinates field site + amp • change)) 0 =
      momentum lag field (1,0,0) site * change.1 + momentum lag field (0,1,0) site * change.2.1 +
        momentum lag field (0,0,1) site * change.2.2 := by
  have curve : HasDerivAt (fun amp : ℝ => (site, coordinates field site + amp • change)) (0, change) 0 := by
    apply (hasDerivAt_const 0 site).prodMk
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const change).const_add (coordinates field site))
  let linear := fderiv ℝ lag (site, coordinates field site)
  have atZero : (site, coordinates field site + (0 : ℝ) • change) = (site, coordinates field site) := by simp
  have actual := regular.hasFDerivAt.comp_hasDerivAt_of_eq 0 curve atZero.symm
  have decomp : ((0 : Site), change) = change.1 • ((0, 1, 0, 0) : Site × ScalarJet) +
      change.2.1 • (0,0,1,0) + change.2.2 • (0,0,0,1) := by ext <;> simp
  refine actual.deriv.trans ?_
  change linear (0, change) = _
  rw [decomp, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul, momentum, linear]
  ring

theorem test_coordinates_zero (test : chamberTests) {site : Site} (outside : site ∉ tsupport test.val) :
    coordinates (testField test) site = 0 := by
  have diff : DifferentiableAt ℝ (uncurry (testField test)) site := (CylinderChamberDensity.test_properties test).1.differentiable (by simp) site
  simp only [coordinates, PhysicalChamberJets.axis_eq_fderiv diff]
  change (test.val site, fderiv ℝ test.val site _, fderiv ℝ test.val site _) = 0
  simp [fderiv_of_notMem_tsupport ℝ outside, image_eq_zero_of_notMem_tsupport outside]

theorem euler_continuousAt {lag : Site × ScalarJet → ℝ} {height : Field ℝ} {site : Site}
    (smooth : ContDiffAt ℝ ∞ (uncurry height) site) (lagSmooth : ContDiffAt ℝ ∞ lag (site, coordinates height site)) :
    ContinuousAt (euler lag height) site := by
  have flux (velocity : ScalarJet) := momentum_regular smooth lagSmooth velocity
  exact ((flux (1,0,0)).continuousAt.sub (((flux (0,1,0)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)).sub
    (((flux (0,0,1)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)

theorem firstVariation_euler {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} (test : chamberTests)
    (smooth : ∀ site ∈ tsupport test.val, ContDiffAt ℝ ∞ (uncurry height) site)
    (lagSmooth : ∀ site ∈ tsupport test.val, ContDiffAt ℝ ∞ (lagrangian (sectionSlice sectionMap) param) (site, coordinates height site)) :
    firstVariation param sectionMap height test = chamber (fun site => 3 *
      (test.val site * euler (lagrangian (sectionSlice sectionMap) param) height site)) := by
  let lag := lagrangian (sectionSlice sectionMap) param
  let carrier := tsupport test.val
  let field := testField test
  let flux := momentum lag height
  let main := fun site => test.val site * euler lag height site
  let horizontal := tangent (test.val * flux (0,1,0)) 0
  let vertical := tangent (test.val * flux (0,0,1)) 1
  let actual := fun site : Site => 3 * deriv (fun amp : ℝ => lag (site, coordinates height site + amp • coordinates field site)) 0
  have testReg := (CylinderChamberDensity.test_properties test).1
  have compact : IsCompact carrier := (CylinderChamberDensity.test_properties test).2.1
  have firstRep : firstVariation param sectionMap height test = chamber actual := rfl
  have localLine {site} (hs : site ∈ carrier) : actual =ᶠ[𝓝 site] fun loc =>
      3 * (fderiv ℝ lag (loc, coordinates height loc) ((0 : Site), coordinates field loc)) := by
    have cont := (contDiffAt_id.prodMk (coordinates_regular (smooth site hs))).continuousAt
    have hood : ∀ᶠ loc in 𝓝 site, ContDiffAt ℝ 1 lag (loc, coordinates height loc) :=
      cont (((lagSmooth site hs).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide))
    filter_upwards [hood] with loc reg
    let velocity := coordinates field loc
    have path : HasDerivAt (fun amp : ℝ => (loc, coordinates height loc + amp • velocity)) (0, velocity) 0 := by
      apply (hasDerivAt_const 0 loc).prodMk
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const velocity).const_add (coordinates height loc))
    exact congrArg (fun value : ℝ => 3 * value) (((reg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp)).deriv)
  have contMain {site} (hs : site ∈ carrier) : ContinuousAt main site := testReg.continuous.continuousAt.mul
    (euler_continuousAt (smooth site hs) (lagSmooth site hs))
  have repLeft : chamber actual = ∫ site in carrier, actual site := by
    apply FoldedGateCompactTestDerivative.chamber_on_support test
    · intro site hs
      have changeReg : ContDiffAt ℝ ∞ (coordinates field) site := coordinates_regular testReg.contDiffAt
      have linear : ContinuousAt (fun loc => fderiv ℝ lag (loc, coordinates height loc)) site :=
        ((lagSmooth site hs).continuousAt_fderiv (by simp)).comp (f := fun loc => (loc, coordinates height loc))
          (continuousAt_id.prodMk (coordinates_regular (smooth site hs)).continuousAt)
      have applied := linear.clm_apply ((continuousAt_const (y := (0 : Site))).prodMk changeReg.continuousAt)
      exact (continuousAt_const.mul applied).congr_of_eventuallyEq (localLine hs)
    · intro site out
      simp [actual, field, test_coordinates_zero test out]
  have repRight : chamber (fun site => 3 * main site) = ∫ site in carrier, 3 * main site :=
    FoldedGateCompactTestDerivative.chamber_on_support test (fun _ hs => continuousAt_const.mul (contMain hs))
      (fun site out => by simp [main, image_eq_zero_of_notMem_tsupport out])
  have compactFlux (velocity : ScalarJet) (index : Fin 2) := localized_derivative (domain := carrier)
    (fun site hs => (momentum_regular (smooth site hs) (lagSmooth site hs) velocity).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    testReg compact Subset.rfl index
  have mainContinuous : ContinuousOn main carrier := fun site hs => (contMain hs).continuousWithinAt
  have mainInt : IntegrableOn main carrier := mainContinuous.integrableOn_compact compact
  have hor := compactFlux (0,1,0) 0
  have ver := compactFlux (0,0,1) 1
  have sumRep : (∫ site in carrier, actual site) = ∫ site in carrier, 3 * ((main + horizontal) site + vertical site) := by
    apply setIntegral_congr_fun compact.measurableSet
    intro site hs
    have split := line_derivative ((lagSmooth site hs).differentiableAt (by simp)) (coordinates field site)
    have product (velocity : ScalarJet) (index : Fin 2) : tangent (test.val * flux velocity) index site =
        test.val site * tangent (flux velocity) index site + flux velocity site * tangent test.val index site := by
      have reg := momentum_regular (smooth site hs) (lagSmooth site hs) velocity
      rw [tangent, ((testReg.differentiable (by simp) site).hasFDerivAt.mul (reg.differentiableAt (by simp)).hasFDerivAt).fderiv]
      rfl
    have testAxis (index) : derivAxis index field site.1 site.2 = tangent test.val index site :=
      PhysicalChamberJets.axis_eq_fderiv (field := field) (testReg.differentiable (by simp) site) index
    dsimp only [actual, main, horizontal, vertical, Pi.add_apply]
    rw [split, product, product]
    simp only [coordinates, testAxis, euler, flux, field, testField, lag]
    ring
  rw [firstRep, repLeft, ← show chamber (fun site => 3 * main site) = _ from rfl, repRight, sumRep,
    integral_const_mul, integral_const_mul, integral_add (mainInt.add hor.1.integrableOn) ver.1.integrableOn,
    ver.2, add_zero]
  simp only [Pi.add_apply, integral_add mainInt hor.1.integrableOn, hor.2, add_zero]

end Cartan.FoldedContactEulerTesting
