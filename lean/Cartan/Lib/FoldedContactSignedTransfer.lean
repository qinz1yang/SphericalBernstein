import Cartan.Lib.FoldedContactCoefficientComparison
import Cartan.Lib.FoldedHessianIndexComparison
import Cartan.Spec.folded_chamber_signed_form_transfer

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedContactSignedTransfer

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral FoldedContactShiftEnergy
open FoldedContactJetIntegration FoldedContactCoefficientComparison

theorem slice_form (sl : Slice) (speedZ shift value : ℝ) (vel : Coords 2) (len : sl.length ≠ 0) :
    CylinderBranchJetBounds.jetDensity sl speedZ shift vel value = massRatio sl *
      form ⟨sl.curv, sl.speed, speedZ / sl.length⟩ shift value (normalizedSlope sl (vel 0) (vel 1)) := by
  simp only [CylinderBranchJetBounds.jetDensity, massRatio, form, normalizedSlope, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero]
  let ratio := Real.sqrt (1 + sl.speed ^ 2)
  have pos : 0 < ratio := Real.sqrt_pos.mpr (by positivity)
  have sqr : ratio ^ 2 = 1 + sl.speed ^ 2 := Real.sq_sqrt (by positivity)
  change _ = sl.jac * ratio * _
  simp only [← sqr, Real.sqrt_sq pos.le]
  field_simp [len, pos.ne']
  ring

theorem shifted_norm (points : Field (Vec 3)) (param shift : ℝ) (test : chamberTests) (arg : ℝ × ℝ)
    (len : (measureSlice points param arg.1 arg.2).length ≠ 0) :
    shiftedJet points param shift test arg = weight points param arg * form (dataAt points param arg.1 arg.2)
      shift (test.val arg) (slope points param (testField test) arg) := by
  have radial : derivAxis 0 (testField test) arg.1 arg.2 = CylinderChamberDensity.radialD test.val arg :=
    (CylinderChamberDensity.radial_hasDerivAt test _ _).deriv
  have angular : derivAxis 1 (testField test) arg.1 arg.2 = CylinderChamberDensity.angularD test.val arg :=
    (CylinderChamberDensity.angular_hasDerivAt test _ _).deriv
  unfold shiftedJet weight FoldedContactJetIntegration.slope
  dsimp only
  rw [slice_form _ _ _ _ _ len, radial, angular]
  exact (mul_assoc ..).symm

theorem zero_shifted (zeroFormula : Spec.folded_chamber_zero_fiber_hessian) {param : ℝ}
    {sectionMap : Field (Vec 4)} (regular : Regular (sectionSlice sectionMap))
    (factor : HasFiberDensity param (sectionSlice sectionMap)) (test : chamberTests) :
    areaHessian param sectionMap 0 test = chamber (shiftedJet (sectionSlice sectionMap) param 0 test) := by
  rw [area_eq factor 0 test (by intro arg _ idx; simp)]
  apply chamber_congr
  intro arg ha
  let points := sectionSlice sectionMap
  have zeroSlope : slope points param (0 : Field ℝ) arg = 0 := by
    ext idx; fin_cases idx <;> simp [FoldedContactJetIntegration.slope, normalizedSlope, derivAxis]
  change integrand points param 0 test arg = shiftedJet points param 0 test arg
  rw [shifted_norm _ _ _ _ _ (regular.2 arg.1 arg.2 ha.2).2.1.ne', integrand, zeroSlope]
  dsimp only [Pi.zero_apply]
  rw [zeroFormula]
  simp only [form, zero_mul, add_zero, points]

theorem error_threshold {data : MovingData} {param : ℝ} (hp : 0 ≤ param) (cyl : CylinderBounds data param)
    (shift : ℝ) : ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ {points : Field (Vec 3)},
      Regular (angularSlice data param) → Regular points →
      CoefficientsClose param (angularSlice data param) points tolerance →
      ∀ test arg, arg ∈ strip → |shiftedJet points param shift test arg - shiftedJet (angularSlice data param) param shift test arg| ≤
        energyJet (angularSlice data param) param test arg / 65536 := by
  obtain ⟨tol, ht, compare⟩ := relative_threshold shift
  refine ⟨tol, ht, ?_⟩
  intro points regular₀ regular close test arg ha
  let ref := angularSlice data param
  let sl := measureSlice ref param arg.1 arg.2
  let moved := measureSlice points param arg.1 arg.2
  let fiber := dataAt ref param arg.1 arg.2
  let next := dataAt points param arg.1 arg.2
  let direction := slope ref param (testField test) arg
  let after := slope points param (testField test) arg
  let mass := massRatio moved / massRatio sl
  obtain ⟨shape, speed, gradient, _⟩ := cyl.slice arg.1 arg.2 ha.2
  change (∑ index, fiber.curv index ^ 2) < 25 at shape
  change Real.sqrt (1 + fiber.speed ^ 2) < 13 / 10 at speed
  change |fiber.gradient| < 2 at gradient
  have cb (idx : Fin 4) : |fiber.curv idx| ≤ 5 := by
    have lower := Finset.single_le_sum (fun (i : Fin 4) (_ : i ∈ Finset.univ) => sq_nonneg (fiber.curv i)) (Finset.mem_univ idx)
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).mp (by rw [sq_abs]; linarith only [lower, shape])
  have sb : |fiber.speed| ≤ 5 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).mp
    rw [sq_abs]
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + fiber.speed ^ 2),
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 + fiber.speed ^ 2)] : -(13/10 : ℝ) < Real.sqrt (1 + fiber.speed ^ 2)) speed]
  obtain ⟨cc, cs, cg, cm, slopeClose⟩ := close arg.1 arg.2 ha.2
  obtain ⟨_, len, gaps⟩ := regular₀.2 arg.1 arg.2 ha.2
  have cosPos : 0 < Real.cos (3 * arg.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha.2.1, Real.pi_pos], by linarith [ha.2.2]⟩
  have jac : 0 < sl.jac := div_pos (mul_pos len (Finset.prod_pos fun idx _ => gaps idx)) cosPos
  have mpos : 0 < massRatio sl := mul_pos jac (Real.sqrt_pos.mpr (by positivity))
  have massClose : |mass - 1| ≤ tol := by
    have eqn : mass - 1 = (massRatio moved - massRatio sl) / massRatio sl := by dsimp [mass]; field_simp
    rw [eqn, abs_div, abs_of_pos mpos]
    exact (div_le_iff₀ mpos).mpr cm
  have bound := compare fiber next mass (test.val arg) direction after cb sb (by linarith only [gradient])
    cc cs cg massClose (slopeClose _ _)
  have mEq : weight points param arg = weight ref param arg * mass := by
    unfold weight
    change _ * massRatio moved = (_ * massRatio sl) * (massRatio moved / massRatio sl)
    field_simp [mpos.ne']
  rw [shifted_norm _ _ _ _ _ (regular.2 arg.1 arg.2 ha.2).2.1.ne', shifted_norm _ _ _ _ _ len.ne', energy_jet_norm, mEq]
  change |weight ref param arg * mass * form next shift (test.val arg) after -
      weight ref param arg * form fiber shift (test.val arg) direction| ≤ weight ref param arg * _ / 65536
  have wn := weight_nonneg hp regular₀ ha
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg wn, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left bound wn

private theorem integral_mono {points first : Field (Vec 3)} {sigma tau param : ℝ} (hp : 0 ≤ param)
    (regular₁ : Regular points) (regular₂ : Regular first) (test : chamberTests)
    (order : ∀ arg ∈ strip, shiftedJet points param sigma test arg ≤ shiftedJet first param tau test arg) :
    chamber (shiftedJet points param sigma test) ≤ chamber (shiftedJet first param tau test) := by
  have h1 := shifted_integrable hp regular₁ sigma test
  have h2 := shifted_integrable hp regular₂ tau test
  rw [chamber_eq h1, chamber_eq h2]
  exact integral_mono_ae h1 h2 (CylinderTestJets.ae_mem_strip.mono order)

theorem signed_transfer : Spec.folded_chamber_signed_form_transfer := by
  intro zeroFormula moving param positive cyl index
  let gamma : ℝ := 255 / 65536
  obtain ⟨lo, hlo, lower⟩ := error_threshold positive.le cyl (-gamma)
  obtain ⟨hi, hhi, upper⟩ := error_threshold positive.le cyl gamma
  refine ⟨min lo hi, lt_min hlo hhi, ?_⟩
  intro sectionMap
  dsimp only
  intro refRegular regular close factor
  let actual := sectionSlice sectionMap
  let ref := angularSlice moving param
  have widen {tol : ℝ} (b : min lo hi ≤ tol) : CoefficientsClose param ref actual tol := by
    intro time label hl
    obtain ⟨cc,cs,cg,cm,cd⟩ := close time label hl
    have angle : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hl.1, Real.pi_pos], by linarith [hl.2]⟩
    obtain ⟨_, len, gaps⟩ := refRegular.2 time label hl
    have jac : 0 < (measureSlice ref param time label).jac :=
      div_pos (mul_pos len (Finset.prod_pos fun idx _ => gaps idx)) angle
    refine ⟨fun idx => (cc idx).trans b, cs.trans b, cg.trans b, cm.trans (mul_le_mul_of_nonneg_right b ?_),
      fun time ang => (cd time ang).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))⟩
    exact mul_nonneg jac.le (Real.sqrt_nonneg _)
  have formEq (shift : ℝ) (test : chamberTests) : chamber (shiftedJet actual param shift test) =
      areaHessian param sectionMap 0 test + shift * energySq param sectionMap (testField test) := by
    rw [chamber_shifted_eq positive.le regular, zero_shifted zeroFormula regular factor, energy_sq_eq]
  apply FoldedHessianIndexComparison.brackets_of_comparison index
  · intro test
    rw [shifted_eq, sub_eq_add_neg, ← neg_mul, ← formEq (-gamma)]
    apply integral_mono positive.le refRegular regular test
    intro arg ha
    have pair := (abs_le.mp (lower refRegular regular (widen (min_le_left lo hi)) test arg ha)).1
    rw [shifted_affine ref param (-gamma)] at pair
    rw [shifted_affine ref param (-(1 / 256))]
    dsimp only [gamma] at pair
    linarith only [pair]
  · intro test
    rw [shifted_eq, ← formEq gamma]
    apply integral_mono positive.le regular refRegular test
    intro arg ha
    have pair := (abs_le.mp (upper refRegular regular (widen (min_le_right lo hi)) test arg ha)).2
    rw [shifted_affine ref param gamma] at pair
    rw [shifted_affine ref param (1 / 256)]
    dsimp only [gamma] at pair
    linarith only [pair]

end Cartan.FoldedContactSignedTransfer
