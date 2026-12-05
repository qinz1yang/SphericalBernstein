import Cartan.Lib.FoldedEnergyJetSpace
import Cartan.Lib.CompactParameterHessian

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.FoldedAreaJetVariations

open Folded SharpContinuation FoldedEnergyTesting FoldedContactWeakVariation FoldedCenterPreparation
open FoldedPrescribedVolumePairing FoldedGatedEnergyIntegrability FoldedEnergyJetSpace

abbrev Joint := Site × Jet
abbrev Integrand := Joint → ℝ

def gradient (lag : Integrand) (point : Joint) (test : Jet) := fderiv ℝ lag point (0,test)

def curvature (lag : Integrand) (point : Joint) (field test : Jet) :=
  fderiv ℝ (fderiv ℝ lag) point (0,field) (0,test)

def testGradient (lag : Integrand) (base : Field ℝ) (test : chamberTests) (site : Site) :=
  3 * gradient lag (site,jetAt base site) (jetAt (testField test) site)

def mixedDensity (lag : Integrand) (base left right : Field ℝ) (site : Site) :=
  3 * curvature lag (site,jetAt base site) (jetAt left site) (jetAt right site)

def mixed (param : ℝ) (sectionMap : Field (Vec 4)) (base left right : Field ℝ) :=
  ∫ site, mixedDensity (uncurry (density (sectionSlice sectionMap) param)) base left right site ∂stripMeasure

private theorem ray_rate (site : Site) (base vel : Jet) (amp : ℝ) :
    HasDerivAt (fun coeff : ℝ => (site,base + coeff • vel)) (0,vel) amp :=
  (hasDerivAt_const amp site).prodMk (by simpa only [one_smul,id_eq] using ((hasDerivAt_id amp).smul_const vel).const_add base)

theorem gradient_ray {lag : Integrand} {site : Site} {base vel : Jet} {amp : ℝ}
    (diff : DifferentiableAt ℝ lag (site,base + amp • vel)) :
    HasDerivAt (fun coeff : ℝ => lag (site,base + coeff • vel)) (gradient lag (site,base + amp • vel) vel) amp :=
  diff.hasFDerivAt.comp_hasDerivAt amp (ray_rate site base vel amp)

theorem curvature_ray {lag : Integrand} {site : Site} {base left right : Jet} {amp : ℝ}
    (smooth : ContDiffAt ℝ ∞ lag (site,base + amp • left)) :
    HasDerivAt (fun coeff : ℝ => gradient lag (site, base + coeff • left) right)
      (curvature lag (site,base + amp • left) left right) amp := by
  have diff := (smooth.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have along := diff.hasFDerivAt.comp_hasDerivAt amp (ray_rate site base left amp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((0,right) : Joint)).hasFDerivAt.comp_hasDerivAt amp along

private theorem first_line {lag : Integrand} {site : Site} {base vel : Jet} (smooth : ContDiffAt ℝ ∞ lag (site,base)) :
    deriv (fun amp : ℝ => lag (site,base + amp • vel)) 0 = gradient lag (site,base) vel := by
  have h : DifferentiableAt ℝ lag (site, base + (0 : ℝ) • vel) := by simpa using smooth.differentiableAt (by simp)
  simpa only [zero_smul,add_zero] using (gradient_ray h).deriv

private theorem second_line {lag : Integrand} {site : Site} {base vel : Jet} (smooth : ContDiffAt ℝ ∞ lag (site,base)) :
    deriv (deriv (fun amp : ℝ => lag (site,base + amp • vel))) 0 = curvature lag (site,base) vel vel := by
  have path := ray_rate site base vel 0
  have near : Tendsto (fun amp : ℝ => (site,base + amp • vel)) (𝓝 0) (𝓝 (site,base)) := by simpa using path.continuousAt.tendsto
  have nearby := (smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by decide)
  have agree : deriv (fun amp : ℝ => lag (site,base + amp • vel)) =ᶠ[𝓝 0] fun amp => gradient lag (site,base + amp • vel) vel :=
    (near.eventually nearby).mono fun amp diff => (gradient_ray (diff.differentiableAt one_ne_zero)).deriv
  have h : ContDiffAt ℝ ∞ lag (site,base + (0 : ℝ) • vel) := by simpa using smooth
  simpa only [zero_smul,add_zero] using agree.deriv_eq.trans (curvature_ray (right := vel) h).deriv

theorem test_smooth (test : chamberTests) : ChamberSmooth (testField test) := (CylinderChamberDensity.test_properties test).1.contDiffOn

theorem test_gradient_zero (lag : Integrand) (base : Field ℝ) {test : chamberTests} {site : Site} (off : site ∉ tsupport test.val) :
    testGradient lag base test site = 0 := by simp [testGradient, gradient, jet_test_zero off, show ((0,0) : Joint) = 0 from rfl]

theorem mixed_zero_right (lag : Integrand) (base left : Field ℝ) {test : chamberTests} {site : Site} (off : site ∉ tsupport test.val) :
    mixedDensity lag base left (testField test) site = 0 := by simp [mixedDensity, curvature, jet_test_zero off, show ((0,0) : Joint) = 0 from rfl]

theorem compact_integration {test : chamberTests} {integrand : Site → ℝ}
    (continuous : ContinuousOn integrand (tsupport test.val)) (zero : ∀ site ∉ tsupport test.val, integrand site = 0) :
    Integrable integrand stripMeasure ∧ (∫ site, integrand site ∂stripMeasure) = ∫ site in tsupport test.val, integrand site := by
  obtain ⟨_, compact, support⟩ := CylinderChamberDensity.test_properties test
  have full : Integrable integrand := (continuous.integrableOn_compact compact).integrable_of_forall_notMem_eq_zero zero
  rw [stripMeasure_eq]
  exact ⟨full.integrableOn, (setIntegral_eq_integral_of_forall_compl_eq_zero (fun site outside => zero _ (fun h => outside (support h)))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero zero).symm⟩

private theorem normalized_integral {original actual : Site → ℝ} (integrable : Integrable actual stripMeasure)
    (same : EqOn original actual chamber) :
    (∫ time : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6), original (time,label)) = ∫ site, actual site ∂stripMeasure := by
  rw [stripMeasure, integral_prod _ integrable]
  apply integral_congr_ae
  filter_upwards with time
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6), ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  exact setIntegral_congr_fun measurableSet_Ioo fun label inside => same ⟨mem_univ _,inside⟩

theorem curvature_symmetric {lag : Integrand} {point : Joint} (reg : ContDiffAt ℝ ∞ lag point) (left right : Jet) :
    curvature lag point left right = curvature lag point right left :=
  (reg.isSymmSndFDerivAt (by simp)).eq (0,left) (0,right)

theorem first_regular {lag : Integrand} {base : Field ℝ} (baseSmooth : ChamberSmooth base) (test : chamberTests) {site : Site}
    (inside : site ∈ chamber) (joint : ContDiffAt ℝ ∞ lag (site, jetAt base site)) :
    ContDiffAt ℝ ∞ (testGradient lag base test) site := by
  have first := joint.fderiv_right (m := ∞) (by simp)
  have pos : ContDiffAt ℝ ∞ (fun arg : Site => (arg,jetAt base arg)) site := contDiffAt_id.prodMk (jet_regular baseSmooth inside)
  exact contDiffAt_const.mul ((first.comp site pos).clm_apply (contDiffAt_const.prodMk (jet_regular (test_smooth test) inside)))

theorem mixed_regular {lag : Integrand} {base left right : Field ℝ} (bs : ChamberSmooth base) (ls : ChamberSmooth left)
    (rs : ChamberSmooth right) {site : Site} (inside : site ∈ chamber) (joint : ContDiffAt ℝ ∞ lag (site, jetAt base site)) :
    ContDiffAt ℝ ∞ (mixedDensity lag base left right) site := by
  have second := (joint.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have pos : ContDiffAt ℝ ∞ (fun arg : Site => (arg,jetAt base arg)) site := contDiffAt_id.prodMk (jet_regular bs inside)
  exact contDiffAt_const.mul (((second.comp site pos).clm_apply (contDiffAt_const.prodMk (jet_regular ls inside))).clm_apply
    (contDiffAt_const.prodMk (jet_regular rs inside)))

theorem first_integral {param : ℝ} {sectionMap : Field (Vec 4)} {base : Field ℝ} (smooth : ChamberSmooth base)
    (joint : ∀ site ∈ chamber, ContDiffAt ℝ ∞ (uncurry (density (sectionSlice sectionMap) param)) (site, jetAt base site))
    (test : chamberTests) : firstVariation param sectionMap base test =
      ∫ site in tsupport test.val, testGradient (uncurry (density (sectionSlice sectionMap) param)) base test site := by
  let lag := uncurry (density (sectionSlice sectionMap) param)
  have support := (CylinderChamberDensity.test_properties test).2.2
  obtain ⟨finite, compactEq⟩ := compact_integration (test := test)
    (fun site h => (first_regular smooth test (support h) (joint site (support h))).continuousAt.continuousWithinAt)
    (fun _ off => test_gradient_zero lag base off)
  apply Eq.trans _ compactEq
  apply normalized_integral (original := fun site => 3 * deriv (fun amp : ℝ => lag (site,jetAt base site + amp • jetAt (testField test) site)) 0) finite
  intro site inside
  exact congrArg (fun arg : ℝ => 3 * arg) (first_line (vel := jetAt (testField test) site) (joint site inside))

theorem mixed_integral {lag : Integrand} {base left : Field ℝ} (bs : ChamberSmooth base) (ls : ChamberSmooth left)
    (joint : ∀ site ∈ chamber, ContDiffAt ℝ ∞ lag (site,jetAt base site)) (test : chamberTests) :
    let field := mixedDensity lag base left (testField test)
    Integrable field stripMeasure ∧ (∫ site, field site ∂stripMeasure) = ∫ site in tsupport test.val, field site := by
  have support := (CylinderChamberDensity.test_properties test).2.2
  exact compact_integration (test := test) (fun site h => (mixed_regular bs ls (test_smooth test) (support h)
    (joint site (support h))).continuousAt.continuousWithinAt) (fun _ off => mixed_zero_right lag base left off)

theorem hessian_eq_mixed {param : ℝ} {sectionMap : Field (Vec 4)} {base : Field ℝ} (smooth : ChamberSmooth base)
    (joint : ∀ site ∈ chamber, ContDiffAt ℝ ∞ (uncurry (density (sectionSlice sectionMap) param)) (site,jetAt base site))
    (test : chamberTests) : areaHessian param sectionMap base test = mixed param sectionMap base (testField test) (testField test) := by
  let lag := uncurry (density (sectionSlice sectionMap) param)
  apply normalized_integral (original := fun site => 3 * deriv (deriv (fun amp : ℝ => lag (site,jetAt base site + amp • jetAt (testField test) site))) 0)
    (mixed_integral smooth (test_smooth test) joint test).1
  intro site inside
  exact congrArg (fun arg : ℝ => 3 * arg) (second_line (vel := jetAt (testField test) site) (joint site inside))

end Cartan.FoldedAreaJetVariations
