import Cartan.Lib.FoldedContactNormalizedHessian
import Cartan.Lib.FoldedContactJetIntegration
import Cartan.Lib.FoldedEnergyTesting

noncomputable section

open Set Filter Function Topology MeasureTheory Metric
open scoped ContDiff

namespace Cartan.FoldedCenterFirstVariationFiber

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral FoldedContactJetIntegration

abbrev Coeff := (Fin 4 → ℝ) × ℝ × ℝ
abbrev Jet := ℝ × Vec 2

def coefficients (fiber : Fiber) : Coeff := (fiber.curv,fiber.speed,fiber.gradient)

def density (point : Coeff × Jet) := (Fiber.mk point.1.1 point.1.2.1 point.1.2.2).density point.2.1 point.2.2

private theorem regular_fiber (coeff : Coeff) : ContDiffAt ℝ 2 density (coeff,0) := by
  let base : Coeff × Jet := (coeff,0)
  have ratio : 0 < Real.sqrt (1 + coeff.2.1^2) := Real.sqrt_pos.mpr (by positivity)
  have stretch (index : Fin 4) : ContDiff ℝ 2 (fun point : Coeff × Jet => Real.cos point.2.1 - point.1.1 index * Real.sin point.2.1) := by fun_prop
  have grad (index : Fin 2) : ContDiff ℝ 2 (fun point : Coeff × Jet => point.2.2 index) := (contDiff_piLp 2).mp (by fun_prop : ContDiff ℝ 2 (fun point : Coeff × Jet => point.2.2)) index
  have den : (Real.cos base.2.1 - base.1.1 0 * Real.sin base.2.1) ≠ 0 := by simp [base]
  have ratioReg : ContDiffAt ℝ 2 (fun point : Coeff × Jet => Real.sqrt (1+point.1.2.1^2)) base := by fun_prop (disch := positivity)
  let mer := fun point : Coeff × Jet => point.2.2 0 / (Real.cos point.2.1 - point.1.1 0 * Real.sin point.2.1)
  have merReg : ContDiffAt ℝ 2 mer base := (grad 0).contDiffAt.div (stretch 0).contDiffAt den
  let vel := fun point : Coeff × Jet => point.1.2.1 + Real.sqrt (1+point.1.2.1^2) * point.2.2 1 + Real.sin point.2.1 * point.1.2.2 * mer point
  have vs : ContDiffAt ℝ 2 vel base := by dsimp only [vel]; fun_prop
  have product : ContDiffAt ℝ 2 (fun point : Coeff × Jet => ∏ index, (Real.cos point.2.1 - point.1.1 index * Real.sin point.2.1)) base := by
    simp only [Fin.prod_univ_four]
    exact ((((stretch 0).contDiffAt.mul (stretch 1).contDiffAt).mul (stretch 2).contDiffAt).mul (stretch 3).contDiffAt)
  exact (product.mul (((contDiffAt_const.add (merReg.pow 2)).add (vs.pow 2)).sqrt (by positivity))).div ratioReg ratio.ne'

def linear (coeff : Coeff) : Jet →L[ℝ] ℝ :=
  (fderiv ℝ density (coeff,0)).comp (ContinuousLinearMap.inr ℝ Coeff Jet)

theorem linear_continuous : Continuous linear := by
  apply continuous_iff_continuousAt.mpr
  intro coeff
  exact (((regular_fiber coeff).continuousAt_fderiv (by decide)).comp
    (f := fun arg : Coeff => (arg,(0:Jet))) (continuousAt_id.prodMk continuousAt_const)).clm_comp continuousAt_const

private theorem linear_derivative (fiber : Fiber) (value : ℝ) (vel : Vec 2) :
    deriv (fun step : ℝ => fiber.density (step * value) (step • vel)) 0 = linear (coefficients fiber) (value,vel) := by
  let coeff := coefficients fiber
  let input := fun step : ℝ => (coeff,step • ((value,vel) : Jet))
  have line : HasDerivAt input ((0:Coeff),(value,vel)) 0 :=
    (hasDerivAt_const 0 coeff).prodMk (by simpa using (hasDerivAt_id (0:ℝ)).smul_const ((value,vel):Jet))
  have zero : input 0 = (coeff,0) := by dsimp only [input]; rw [zero_smul]
  have reg : DifferentiableAt ℝ density (input 0) := zero.symm ▸ (regular_fiber coeff).differentiableAt (by decide)
  have rate := (reg.hasFDerivAt.comp_hasDerivAt 0 line).deriv
  rw [zero] at rate
  exact rate

def loadJet (points : Field (Vec 3)) (param : ℝ) (test : chamberTests) (site : ℝ × ℝ) :=
  weight points param site * linear (coefficients (dataAt points param site.1 site.2))
    (test.val site,slope points param (testField test) site)

theorem first_eq (sectionMap : Field (Vec 4)) {param : ℝ} (hp : 0 < param) (reg : Regular (sectionSlice sectionMap))
    (test : chamberTests) : FoldedEnergyTesting.firstVariation param sectionMap 0 test = chamber (loadJet (sectionSlice sectionMap) param test) := by
  let points := sectionSlice sectionMap
  unfold FoldedEnergyTesting.firstVariation chamber
  apply integral_congr_ae
  filter_upwards [] with time
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro label insideLabel
  let site := (time,label)
  have inside : site ∈ strip := ⟨trivial,insideLabel⟩
  let fiber := dataAt points param site.1 site.2
  let sl := measureSlice points param site.1 site.2
  let dx := derivAxis 0 (testField test) site.1 site.2
  let dz := derivAxis 1 (testField test) site.1 site.2
  let value := test.val site
  let vel := slope points param (testField test) site
  let mass := timeWeight param site.1 / timeRate param site.1 * Real.cos (3*site.2) * massRatio sl
  have factor := FoldedContactNormalizedHessian.contact_identity param points hp reg
  have stretches : ∀ᶠ step : ℝ in 𝓝 0, ∀ index, 0 < Real.cos (step * value) - sl.curv index * Real.sin (step * value) := by
    rw [eventually_all]
    intro index
    have cont : ContinuousAt (fun step : ℝ => Real.cos (step * value) - sl.curv index * Real.sin (step * value)) 0 := by fun_prop
    exact cont.tendsto.eventually_const_lt (by simp)
  have same : (fun step => contactDensity points param site.1 site.2 (step*value) (step*dx) (step*dz)) =ᶠ[𝓝 0]
      fun step => mass * fiber.density (step*value) (step • vel) := by
    filter_upwards [stretches] with step small
    rw [factor site.1 site.2 inside.2 _ small]
    congr 2
    ext index
    fin_cases index <;> simp [normalizedSlope,vel,FoldedContactJetIntegration.slope,dx,dz] <;> ring
  have zero (index : Fin 2) : derivAxis index (0:Field ℝ) site.1 site.2 = 0 := by simp [derivAxis]
  change 3 * deriv (fun step => contactDensity points param site.1 site.2 (0 + step*value)
    (derivAxis 0 0 site.1 site.2 + step*dx) (derivAxis 1 0 site.1 site.2 + step*dz)) 0 = _
  simp only [zero,zero_add]
  rw [same.deriv_eq,deriv_const_mul_field,linear_derivative]
  change 3 * (mass * _) = weight points param site * _
  unfold mass weight MovingWindowForms.radialMass
  dsimp only [sl,fiber,value,vel]
  ring

theorem load_integrable {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (reg : Regular points) (test : chamberTests) :
    Integrable (loadJet points param test) CylinderTestJets.stripMeasure := by
  apply integrable_of_test test
  · intro site hs
    apply ContinuousAt.continuousWithinAt
    have jets := continuous_slice hp reg hs
    let sl := fun pos : ℝ × ℝ => measureSlice points param pos.1 pos.2
    have lenNe : (sl site).length ≠ 0 := (reg.2 _ _ hs.2).2.1.ne'
    have ratio : 0 < Real.sqrt (1+(sl site).speed^2) := Real.sqrt_pos.mpr (by positivity)
    have rate := (CylinderTailWeight.rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
    have mass := (CylinderTailWeight.mass_continuous hp).continuousAt.comp (continuousAt_fst (p := site))
    have cv := continuousAt_pi.mpr jets.curv
    have lin := linear_continuous.continuousAt.comp (cv.prodMk (jets.speed.prodMk (jets.speedZ.div jets.length lenNe)))
    have testReg := (CylinderChamberDensity.test_properties test).1
    have axis (index : Fin 2) := (CylinderInteriorPartialJets.axis_regular (field := testField test) (order := 0) index
      (testReg.contDiffAt.of_le (by simp) : ContDiffAt ℝ 1 _ site)).continuousAt
    have cov : ContinuousAt (slope points param (testField test)) site := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp
      apply continuousAt_pi.mpr
      intro index
      fin_cases index
      · exact (axis 1).div jets.length lenNe
      · exact ((rate.mul (axis 0)).sub (jets.drift.mul (axis 1))).div (continuousAt_const.add (jets.speed.pow 2)).sqrt ratio.ne'
    exact ((mass.mul (by fun_prop)).mul (jets.jac.mul (continuousAt_const.add (jets.speed.pow 2)).sqrt)).mul
      (lin.clm_apply (testReg.continuous.continuousAt.prodMk cov))
  · intro site outside
    have radial := (CylinderChamberDensity.radial_hasDerivAt test site.1 site.2).deriv
    have angular := (CylinderChamberDensity.angular_hasDerivAt test site.1 site.2).deriv
    have dx : derivAxis 0 (testField test) site.1 site.2 = 0 := by
      change deriv (fun time => test.val (time,site.2)) site.1 = 0
      rw [radial]; simp [CylinderChamberDensity.radialD,fderiv_of_notMem_tsupport ℝ outside]
    have dz : derivAxis 1 (testField test) site.1 site.2 = 0 := by
      change deriv (fun label => test.val (site.1,label)) site.2 = 0
      rw [angular]; simp [CylinderChamberDensity.angularD,fderiv_of_notMem_tsupport ℝ outside]
    have zero : (test.val site,slope points param (testField test) site) = (0 : Jet) := by
      apply Prod.ext (image_eq_zero_of_notMem_tsupport outside)
      ext index
      fin_cases index <;> simp [FoldedContactJetIntegration.slope,normalizedSlope,dx,dz]
    simp only [loadJet,zero,map_zero,mul_zero]

end Cartan.FoldedCenterFirstVariationFiber
