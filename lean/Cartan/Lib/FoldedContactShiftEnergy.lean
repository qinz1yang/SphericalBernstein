import Cartan.Lib.FoldedContactTestIntegral

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedContactShiftEnergy

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral

def testVelocity (param : ℝ) (test : chamberTests) (arg : ℝ × ℝ) : Coords 2 :=
  ![timeRate param arg.1 * CylinderChamberDensity.radialD test.val arg,
    CylinderChamberDensity.angularD test.val arg]

def energyJet (points : Field (Vec 3)) (param : ℝ) (test : chamberTests) (arg : ℝ × ℝ) :=
  let sl := measureSlice points param arg.1 arg.2
  let vel := testVelocity param test arg
  MovingWindowForms.radialMass param arg.1 * (3 * Real.cos (3 * arg.2)) * massRatio sl *
    (test.val arg ^ 2 + ((vel 0 - sl.drift * vel 1) ^ 2 / (1 + sl.speed ^ 2) + vel 1 ^ 2 / sl.length ^ 2))

theorem shifted_affine (points : Field (Vec 3)) (param shift : ℝ) (test : chamberTests) (arg : ℝ × ℝ) :
    shiftedJet points param shift test arg = shiftedJet points param 0 test arg + shift * energyJet points param test arg := by
  simp only [shiftedJet, CylinderBranchJetBounds.jetDensity, energyJet, massRatio, testVelocity]
  ring

theorem energy_integrable {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    (test : chamberTests) : Integrable (energyJet points param test) CylinderTestJets.stripMeasure := by
  have eqn : energyJet points param test = shiftedJet points param 1 test - shiftedJet points param 0 test := by
    funext arg
    simp only [Pi.sub_apply, shifted_affine points param 1, one_mul, add_sub_cancel_left]
  rw [eqn]
  exact (shifted_integrable hp regular 1 test).sub (shifted_integrable hp regular 0 test)

theorem chamber_congr {left right : ℝ × ℝ → ℝ} (eqn : ∀ arg ∈ strip, left arg = right arg) : chamber left = chamber right := by
  unfold chamber
  apply integral_congr_ae
  filter_upwards [] with time
  exact intervalIntegral.integral_congr_Ioo_of_le (by positivity) (fun label hl => eqn (time,label) ⟨mem_univ _,hl⟩)

theorem energy_sq_eq (sectionMap : Field (Vec 4)) (param : ℝ) (test : chamberTests) :
    energySq param sectionMap (testField test) = chamber (energyJet (sectionSlice sectionMap) param test) := by
  unfold energySq chamber
  apply integral_congr_ae
  filter_upwards [] with time
  apply intervalIntegral.integral_congr
  intro label _
  have radial : derivAxis 0 (testField test) time label = CylinderChamberDensity.radialD test.val (time,label) :=
    (CylinderChamberDensity.radial_hasDerivAt test time label).deriv
  have angular : derivAxis 1 (testField test) time label = CylinderChamberDensity.angularD test.val (time,label) :=
    (CylinderChamberDensity.angular_hasDerivAt test time label).deriv
  simp only [energyJet, testVelocity, massRatio, MovingWindowForms.radialMass, slopeSq, radial, angular,
    testField, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem shifted_eq (data : MovingData) (param shift : ℝ) (test : chamberTests) :
    shiftedIntegral data param shift test = chamber (shiftedJet (angularSlice data param) param shift test) := by
  unfold shiftedIntegral chamber
  apply integral_congr_ae
  filter_upwards [] with time
  apply intervalIntegral.integral_congr
  intro label _
  simp [shiftedJet, MovingWindowForms.radialMass, CylinderBranchJetBounds.shiftedForm_eval,
    FoldedContactGram.speedRate, derivAxis, (CylinderChamberDensity.radial_hasDerivAt test time label).deriv,
    (CylinderChamberDensity.angular_hasDerivAt test time label).deriv]

theorem chamber_shifted_eq {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    (shift : ℝ) (test : chamberTests) : chamber (shiftedJet points param shift test) =
      chamber (shiftedJet points param 0 test) + shift * chamber (energyJet points param test) := by
  have base := shifted_integrable hp regular 0 test
  have energy := energy_integrable hp regular test
  rw [chamber_eq (shifted_integrable hp regular shift test), chamber_eq base, chamber_eq energy,
    ← integral_const_mul, ← integral_add base (energy.const_mul shift)]
  exact integral_congr_ae (Eventually.of_forall (shifted_affine points param shift test))

theorem fitted_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param) : Regular (angularSlice data param) := by
  refine ⟨fun arg _ => (FoldedFittedCenterHessian.fitted_smooth tube arg).contDiffWithinAt, ?_⟩
  intro time label hl
  have fr := FoldedFittedCenterHessian.fitted_frame (time := time) tube hl
  exact ⟨fr.pointUnit, fr.positive, (tube.regular time label 0 hl (by norm_num)).1.2.2.1⟩

theorem fitted_shift (data : MovingData) {param : ℝ} (hp : 0 ≤ param) (tube : BufferedTube data param)
    (shift : ℝ) (test : chamberTests) :
    shiftedIntegral data param shift test = areaHessian param (roundSection data (fittedRows data param)) 0 test +
      shift * energySq param (roundSection data (fittedRows data param)) (testField test) := by
  rw [FoldedFittedCenterHessian.fitted_center_eq _ _ tube, energy_sq_eq, FoldedFittedCenterHessian.fitted_slice,
    shifted_eq, shifted_eq]
  exact chamber_shifted_eq hp (fitted_regular tube) shift test

theorem energy_nonneg {sectionMap : Field (Vec 4)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular (sectionSlice sectionMap))
    (test : chamberTests) : 0 ≤ energySq param sectionMap (testField test) := by
  rw [energy_sq_eq, chamber_eq (energy_integrable hp regular test)]
  apply integral_nonneg_of_ae
  filter_upwards [CylinderTestJets.ae_mem_strip] with arg ha
  let points := sectionSlice sectionMap
  let sl := measureSlice points param arg.1 arg.2
  obtain ⟨_, length, gaps⟩ := regular.2 arg.1 arg.2 ha.2
  have inside : arg.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) := ha.2
  have angle : 0 < Real.cos (3 * arg.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
  have jac : 0 < sl.jac := div_pos (mul_pos length (Finset.prod_pos fun index _ => gaps index)) angle
  have mass := CylinderTailWeight.mass_nonneg hp arg.1
  unfold energyJet massRatio
  dsimp only
  change 0 ≤ MovingWindowForms.radialMass param arg.1 * (3 * Real.cos (3 * arg.2)) * (sl.jac * _) * _
  positivity

end Cartan.FoldedContactShiftEnergy
