import Cartan.Lib.FoldedContactHessianContinuity
import Cartan.Lib.FoldedContactBlockBudget
import Cartan.Spec.folded_chamber_fiber_budget_integration

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedContactJetIntegration

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral FoldedContactShiftEnergy

def weight (points : Field (Vec 3)) (param : ℝ) (arg : ℝ × ℝ) :=
  MovingWindowForms.radialMass param arg.1 * (3 * Real.cos (3 * arg.2)) * massRatio (measureSlice points param arg.1 arg.2)

def slope (points : Field (Vec 3)) (param : ℝ) (field : Field ℝ) (arg : ℝ × ℝ) :=
  normalizedSlope (measureSlice points param arg.1 arg.2) (timeRate param arg.1 * derivAxis 0 field arg.1 arg.2)
    (derivAxis 1 field arg.1 arg.2)

def integrand (points : Field (Vec 3)) (param : ℝ) (field : Field ℝ) (test : chamberTests) (arg : ℝ × ℝ) :=
  weight points param arg * (dataAt points param arg.1 arg.2).hessian (field arg.1 arg.2)
    (slope points param field arg) (test.val arg) (slope points param (testField test) arg)

theorem norm_slope (sectionMap : Field (Vec 4)) (param : ℝ) (field : Field ℝ) (arg : ℝ × ℝ) :
    ‖slope (sectionSlice sectionMap) param field arg‖ ^ 2 = slopeSq param sectionMap field arg.1 arg.2 := by
  simp [slope, normalizedSlope, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, div_pow,
    slopeSq, Real.sq_sqrt (by positivity : 0 ≤ 1 + (measureSlice (sectionSlice sectionMap) param arg.1 arg.2).speed ^ 2),
    add_comm]

theorem energy_jet_norm (points : Field (Vec 3)) (param : ℝ) (test : chamberTests) (arg : ℝ × ℝ) :
    energyJet points param test arg = weight points param arg * (test.val arg ^ 2 + ‖slope points param (testField test) arg‖ ^ 2) := by
  have radial : derivAxis 0 (testField test) arg.1 arg.2 = CylinderChamberDensity.radialD test.val arg :=
    (CylinderChamberDensity.radial_hasDerivAt test _ _).deriv
  have angular : derivAxis 1 (testField test) arg.1 arg.2 = CylinderChamberDensity.angularD test.val arg :=
    (CylinderChamberDensity.angular_hasDerivAt test _ _).deriv
  simp [energyJet, weight, testVelocity, slope, normalizedSlope, radial, angular, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, div_pow, add_comm, Real.sq_sqrt (by positivity : 0 ≤ (measureSlice points param arg.1 arg.2).speed ^ 2 + 1)]

theorem slope_smul (points : Field (Vec 3)) (param : ℝ) (field : Field ℝ) (scale : ℝ) (arg : ℝ × ℝ) :
    slope points param (fun time label => scale * field time label) arg = scale • slope points param field arg := by
  ext index
  fin_cases index <;> simp [slope, normalizedSlope, derivAxis, deriv_const_mul_field, PiLp.smul_apply] <;> ring

theorem weight_nonneg {param : ℝ} (hp : 0 ≤ param) {points : Field (Vec 3)} (regular : Regular points)
    {arg : ℝ × ℝ} (ha : arg ∈ strip) : 0 ≤ weight points param arg := by
  obtain ⟨_, length, gaps⟩ := regular.2 arg.1 arg.2 ha.2
  have angle : 0 < Real.cos (3 * arg.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha.2.1, Real.pi_pos], by linarith [ha.2.2]⟩
  have jac : 0 < (measureSlice points param arg.1 arg.2).jac :=
    div_pos (mul_pos length (Finset.prod_pos fun index _ => gaps index)) angle
  have mass := CylinderTailWeight.mass_nonneg hp arg.1
  unfold weight massRatio
  positivity

theorem area_eq {sectionMap : Field (Vec 4)} {param : ℝ} (factor : HasFiberDensity param (sectionSlice sectionMap))
    (field : Field ℝ) (test : chamberTests)
    (positive : ∀ arg ∈ strip, ∀ index, 0 < Real.cos (field arg.1 arg.2) -
      (measureSlice (sectionSlice sectionMap) param arg.1 arg.2).curv index * Real.sin (field arg.1 arg.2)) :
    areaHessian param sectionMap field test = chamber (integrand (sectionSlice sectionMap) param field test) := by
  let points := sectionSlice sectionMap
  unfold areaHessian chamber
  apply integral_congr_ae
  filter_upwards [] with time
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro label hl
  let arg := (time,label)
  let sl := measureSlice points param time label
  let height := field time label
  let value := testField test time label
  let radial := derivAxis 0 field time label
  let angular := derivAxis 1 field time label
  let dx := derivAxis 0 (testField test) time label
  let dz := derivAxis 1 (testField test) time label
  let fiber := dataAt points param time label
  let mass := timeWeight param time / timeRate param time * Real.cos (3 * label) * massRatio sl
  let cov := slope points param field arg
  let direction := slope points param (testField test) arg
  have stretches : ∀ᶠ amp : ℝ in 𝓝 0, ∀ index, 0 < Real.cos (height + amp * value) -
      sl.curv index * Real.sin (height + amp * value) := by
    rw [eventually_all]
    intro index
    have cont : ContinuousAt (fun amp => Real.cos (height + amp * value) -
        sl.curv index * Real.sin (height + amp * value)) 0 := by fun_prop
    exact cont.tendsto.eventually_const_lt (by simpa only [zero_mul, add_zero] using positive arg ⟨mem_univ _,hl⟩ index)
  have eqn : (fun amp => contactDensity points param time label (height + amp * value) (radial + amp * dx)
      (angular + amp * dz)) =ᶠ[𝓝 0] (fun amp => mass * fiber.density (height + amp * value) (cov + amp • direction)) := by
    filter_upwards [stretches] with amp h
    rw [factor time label hl _ h]
    congr 2
    ext index
    fin_cases index <;> simp [normalizedSlope, cov, direction, slope, arg, points, dx, dz, radial, angular,
      PiLp.add_apply, PiLp.smul_apply] <;> ring
  have jet := eqn.deriv.deriv_eq
  rw [deriv_const_mul_field', deriv_const_mul_field] at jet
  change _ = mass * fiber.hessian height cov value direction at jet
  change 3 * _ = weight points param arg * fiber.hessian height cov value direction
  rw [jet]
  dsimp only [weight, MovingWindowForms.radialMass, mass, arg, sl]
  ring

theorem integrable {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    {field : Field ℝ} (smooth : ChamberSmooth field) (test : chamberTests)
    (positive : ∀ arg ∈ strip, Real.cos (field arg.1 arg.2) - (measureSlice points param arg.1 arg.2).curv 0 *
      Real.sin (field arg.1 arg.2) ≠ 0) : Integrable (integrand points param field test) CylinderTestJets.stripMeasure := by
  apply integrable_of_test test
  · intro site hs
    apply ContinuousAt.continuousWithinAt
    let sl := fun arg : ℝ × ℝ => measureSlice points param arg.1 arg.2
    have jets := continuous_slice hp regular hs
    have height : ContDiffAt ℝ 1 (Function.uncurry field) site :=
      ((smooth site hs).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hs)).of_le (by simp)
    have testSmooth : ContDiffAt ℝ 1 (Function.uncurry (testField test)) site :=
      (CylinderChamberDensity.test_properties test).1.contDiffAt.of_le (by simp)
    have length := jets.length
    have speed := jets.speed
    have speedZ := jets.speedZ
    have drift := jets.drift
    have curv := jets.curv
    have lenNe : (sl site).length ≠ 0 := (regular.2 site.1 site.2 hs.2).2.1.ne'
    have rate := (CylinderTailWeight.rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
    have ratioPos : 0 < √(1 + (sl site).speed ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have jetCont (func : Field ℝ) (hc : ContDiffAt ℝ 1 (Function.uncurry func) site) :
        ContinuousAt (slope points param func) site := by
      have axis (idx : Fin 2) := (CylinderInteriorPartialJets.axis_regular (order := 0) idx hc).continuousAt
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp (f := fun arg => (slope points param func arg).ofLp)
      apply continuousAt_pi.mpr
      intro idx
      fin_cases idx
      · exact (axis 1).div length lenNe
      · exact ((rate.mul (axis 0)).sub (drift.mul (axis 1))).div ((continuousAt_const.add (speed.pow 2)).sqrt) ratioPos.ne'
    let tuple := fun arg : ℝ × ℝ => (((sl arg).curv, (sl arg).speed, (dataAt points param arg.1 arg.2).gradient),
      (field arg.1 arg.2, slope points param field arg), (test.val arg, slope points param (testField test) arg))
    have ht : ContinuousAt tuple site :=
      ((continuousAt_pi.mpr curv).prodMk (speed.prodMk (speedZ.div length lenNe))).prodMk
        ((height.continuousAt.prodMk (jetCont _ height)).prodMk (testSmooth.continuousAt.prodMk (jetCont _ testSmooth)))
    have coeff := (FoldedContactHessianContinuity.hessian_continuousAt (tuple site) (positive site hs)).comp ht
    have massC := (CylinderTailWeight.mass_continuous hp).continuousAt.comp (continuousAt_fst (p := site))
    have jac := jets.jac
    apply ContinuousAt.mul _ coeff
    exact (massC.mul (by fun_prop)).mul (jac.mul (continuousAt_const.add (speed.pow 2)).sqrt)
  · intro arg outside
    have zero : test.val arg = 0 := image_eq_zero_of_notMem_tsupport outside
    have angular := (CylinderChamberDensity.angular_hasDerivAt test arg.1 arg.2).deriv
    have radial := (CylinderChamberDensity.radial_hasDerivAt test arg.1 arg.2).deriv
    have dx : derivAxis 0 (testField test) arg.1 arg.2 = 0 := by
      change deriv (fun t => test.val (t,arg.2)) arg.1 = 0
      rw [radial]; simp [CylinderChamberDensity.radialD, fderiv_of_notMem_tsupport ℝ outside]
    have dz : derivAxis 1 (testField test) arg.1 arg.2 = 0 := by
      change deriv (fun t => test.val (arg.1,t)) arg.2 = 0
      rw [angular]; simp [CylinderChamberDensity.angularD, fderiv_of_notMem_tsupport ℝ outside]
    have normZero : slope points param (testField test) arg = 0 := by
      ext index
      fin_cases index <;> simp [slope, normalizedSlope, dx, dz]
    simp [integrand, zero, normZero, Fiber.hessian]

theorem stretches_of_budget {fiber : Fiber} (hf : fiber.WithinBudget) {angle : ℝ}
    (bound : |angle| ≤ 1 / 2 ^ 23) (index : Fin 4) : 0 < Real.cos angle - fiber.curv index * Real.sin angle := by
  have leSum := Finset.single_le_sum (fun (idx : Fin 4) (_ : idx ∈ Finset.univ) => sq_nonneg (fiber.curv idx))
    (Finset.mem_univ index)
  have curv : |fiber.curv index| ≤ 5001 / 1000 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5001 / 1000)).mp
    rw [sq_abs]; exact leSum.trans hf.1
  exact lt_of_lt_of_le (by norm_num [FoldedContactBlockBudget.minStretch, FoldedContactBlockBudget.heightGate] :
    0 < FoldedContactBlockBudget.minStretch (5001 / 1000)) (FoldedContactBlockBudget.stretch_bounds bound curv).1

theorem integrate_budget : Spec.folded_chamber_fiber_budget_integration := by
  intro fiberBound param sectionMap hp
  dsimp only
  intro regular factor budget height smooth closed scale hs test
  let points := sectionSlice sectionMap
  let scaled := fun time label => scale * height time label
  let constant : ℝ := scale * (790 / 2 ^ 23 + 350 / 120000)
  have heightBound (arg : ℝ × ℝ) (ha : arg ∈ strip) : |height arg.1 arg.2| ≤ 1 / 2 ^ 23 :=
    closed.1 _ _ ⟨(by linarith [ha.2.1, Real.pi_pos]), ha.2.2.le⟩
  have covBound (arg : ℝ × ℝ) (ha : arg ∈ strip) : ‖slope points param height arg‖ ≤ 1 / 120000 := by
    have eqn := norm_slope sectionMap param height arg
    rw [← Real.sqrt_sq (norm_nonneg _), eqn]
    exact closed.2 _ _ ha.2
  have positive (arg : ℝ × ℝ) (ha : arg ∈ strip) (idx : Fin 4) : 0 < Real.cos (scaled arg.1 arg.2) -
      (measureSlice points param arg.1 arg.2).curv idx * Real.sin (scaled arg.1 arg.2) := by
    apply stretches_of_budget (budget arg.1 arg.2 ha.2)
    dsimp only [scaled]
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (heightBound arg ha)
  have scaledSmooth : ChamberSmooth scaled := contDiffOn_const.mul smooth
  have zeroSmooth : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have first := integrable hp.le regular scaledSmooth test (fun arg ha => (positive arg ha 0).ne')
  have second := integrable hp.le regular zeroSmooth test (by intro arg _; simp)
  have energy := energy_integrable hp.le regular test
  change |areaHessian param sectionMap scaled test - areaHessian param sectionMap 0 test| ≤ _
  rw [area_eq factor scaled test positive, area_eq factor 0 test (by intro arg mem idx; simp), energy_sq_eq,
    chamber_eq first, chamber_eq second, chamber_eq energy, ← integral_sub first second]
  have scaledSlope (arg : ℝ × ℝ) : slope points param scaled arg = scale • slope points param height arg := slope_smul ..
  have zeroSlope (arg : ℝ × ℝ) : slope points param (0 : Field ℝ) arg = 0 := by
    ext idx; fin_cases idx <;> simp [slope, normalizedSlope, derivAxis]
  have pointwise : ∀ᵐ arg ∂CylinderTestJets.stripMeasure,
      ‖integrand points param scaled test arg - integrand points param 0 test arg‖ ≤ constant * energyJet points param test arg := by
    filter_upwards [CylinderTestJets.ae_mem_strip] with arg ha
    have hw := weight_nonneg hp.le regular ha
    have normEstimate := fiberBound (dataAt points param arg.1 arg.2) (budget arg.1 arg.2 ha.2)
      (height arg.1 arg.2) (heightBound arg ha) (slope points param height arg) (covBound arg ha) scale hs
      (test.val arg) (slope points param (testField test) arg)
    rw [Real.norm_eq_abs, energy_jet_norm, integrand, integrand, ← mul_sub, abs_mul, abs_of_nonneg hw, scaledSlope, zeroSlope]
    change weight points param arg * _ ≤ constant * (weight points param arg * _)
    rw [mul_left_comm constant]
    exact mul_le_mul_of_nonneg_left normEstimate hw
  have integrated := norm_integral_le_of_norm_le (energy.const_mul constant) pointwise
  rw [Real.norm_eq_abs, integral_const_mul] at integrated
  apply integrated.trans
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hs.1)
  simpa only [energy_sq_eq, chamber_eq energy] using energy_nonneg hp.le regular test

end Cartan.FoldedContactJetIntegration
