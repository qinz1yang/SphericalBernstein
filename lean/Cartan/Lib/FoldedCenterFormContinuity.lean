import Cartan.Lib.FoldedSharpSegmentEstimate
import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Lib.FoldedContactJetIntegration

noncomputable section

open Set Filter MeasureTheory

namespace Cartan.FoldedCenterFormContinuity

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactJetIntegration FoldedContactShiftEnergy FoldedContactTestIntegral
open FoldedEnergyJetSpace FoldedEnergyTestRealization FoldedAreaJetVariations FoldedMixedTestForms

private theorem fiber_bound (fiber : Fiber) (ready : fiber.WithinBudget) (value : ℝ) (direction : Vec 2) :
    |fiber.hessian 0 0 value direction| ≤ 1000 * (value ^ 2 + ‖direction‖ ^ 2) := by
  let ratio := √(1 + fiber.speed ^ 2)
  let mean := -(∑ i : Fin 4, fiber.curv i)
  let shape := ∑ i : Fin 4, fiber.curv i ^ 2
  have shapePos : 0 ≤ shape := Finset.sum_nonneg fun i _ => sq_nonneg _
  have shapeLe : shape ≤ 36 := ready.1.trans (by norm_num)
  have ratioOne : 1 ≤ ratio := by dsimp [ratio]; exact (Real.one_le_sqrt).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have ratioSq : 1 ≤ ratio ^ 2 := by nlinarith [sq_nonneg (ratio - 1)]
  have speedLe : |fiber.speed| ≤ 2 := by
    have rr : ratio ^ 2 = 1 + fiber.speed ^ 2 := Real.sq_sqrt (by positivity)
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have cap := pow_le_pow_left₀ (zero_le_one.trans ratioOne) ready.2.1 2
    nlinarith only [rr, cap]
  have gradLe := ready.2.2.trans (by norm_num : (2001/1000 : ℝ) ≤ 3)
  have meanLe : |mean| ≤ 24 := by
    rw [show |mean| = |∑ i : Fin 4, fiber.curv i| from abs_neg _]
    calc _ ≤ ∑ i : Fin 4, |fiber.curv i| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ _i : Fin 4, (6 : ℝ) := Finset.sum_le_sum fun i _ => abs_le_of_sq_le_sq
           ((Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => sq_nonneg (fiber.curv j)) (Finset.mem_univ i)).trans (show shape ≤ 6 ^ 2 by linarith)) (by norm_num)
         _ = _ := by norm_num
  have pure : |mean ^ 2 - shape - 4| ≤ 616 := by
    have sqcap := pow_le_pow_left₀ (abs_nonneg _) meanLe 2
    rw [sq_abs] at sqcap
    exact abs_le.mpr ⟨by linarith [sq_nonneg mean], by linarith⟩
  have firstTerm : |‖direction‖ ^ 2 / ratio ^ 2| ≤ ‖direction‖ ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]; exact div_le_self (sq_nonneg _) ratioSq
  have mixedTerm {a b denominator : ℝ} (aBound : |a| ≤ 24) (bBound : |b| ≤ 2) (den : 1 ≤ denominator) (i : Fin 2) :
      |2 * a * b * value * direction i / denominator| ≤ 96 * (|value| * ‖direction‖) := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le den)]
    apply le_trans (div_le_self (abs_nonneg _) den)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have coord : |direction i| ≤ ‖direction‖ := PiLp.norm_apply_le direction i
    calc _ ≤ 2 * 24 * 2 * |value| * ‖direction‖ := by gcongr
         _ = _ := by ring
  have firstCross := mixedTerm meanLe speedLe ratioOne 1
  have secondCross : |2 * fiber.speed * fiber.gradient * value * direction 0 / ratio ^ 2| ≤ 96 * (|value| * ‖direction‖) := by
    rw [show 2 * fiber.speed * fiber.gradient = 2 * fiber.gradient * fiber.speed by ring]
    exact mixedTerm (gradLe.trans (by norm_num)) speedLe ratioSq 0
  have massTerm : |(mean ^ 2 - shape - 4) * value ^ 2| ≤ 616 * value ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg value)]; exact mul_le_mul_of_nonneg_right pure (sq_nonneg _)
  rw [FoldedContactNormalizedHessian.zero_hessian]
  change |‖direction‖ ^ 2 / ratio ^ 2 + 2 * mean * fiber.speed * value * direction 1 / ratio +
    2 * fiber.speed * fiber.gradient * value * direction 0 / ratio ^ 2 + (mean ^ 2 - shape - 4) * value ^ 2| ≤ _
  apply le_trans (abs_add_le ..)
  apply le_trans (add_le_add (abs_add_le ..) massTerm)
  apply le_trans (add_le_add_left (add_le_add (abs_add_le ..) secondCross) _)
  nlinarith only [firstTerm, firstCross, sq_nonneg (|value| - ‖direction‖), sq_abs value, sq_nonneg value, sq_nonneg ‖direction‖]

theorem hessian_zero_bound {param : ℝ} {sectionMap : Field (Vec 4)} (positive : 0 < param)
    (regular : FoldedChamberHessianFiber.Regular (sectionSlice sectionMap))
    (budget : ∀ site ∈ strip, (dataAt (sectionSlice sectionMap) param site.1 site.2).WithinBudget)
    (test : chamberTests) : |areaHessian param sectionMap 0 test| ≤ 1000 * energySq param sectionMap (testField test) := by
  let points := sectionSlice sectionMap
  have factor := FoldedContactNormalizedHessian.contact_identity param points positive regular
  have stretches (site : Site) (_ : site ∈ strip) (index : Fin 4) : 0 < Real.cos (0 : ℝ) - (measureSlice points param site.1 site.2).curv index * Real.sin 0 := by simp
  have finite := FoldedContactJetIntegration.integrable positive.le regular (field := 0) (show ChamberSmooth 0 from contDiffOn_const) test
    (fun site h => (stretches site h 0).ne')
  have energy := energy_integrable positive.le regular test
  rw [area_eq factor 0 test (fun site h index => stretches site h index), energy_sq_eq, chamber_eq finite, chamber_eq energy, ← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (energy.const_mul 1000)
  filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
  have hw := weight_nonneg positive.le regular inside
  have zero : FoldedContactJetIntegration.slope points param 0 site = 0 := by ext index; fin_cases index <;> simp [FoldedContactJetIntegration.slope, normalizedSlope, derivAxis]
  rw [integrand, abs_mul, abs_of_nonneg hw, energy_jet_norm, zero]
  exact (mul_le_mul_of_nonneg_left (fiber_bound _ (budget site inside) (test.val site) (FoldedContactJetIntegration.slope points param (testField test) site)) hw).trans_eq (by ring)

theorem fine_center_bound (moving : MovingData) (dim : ℕ) (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) (cylinder : CylinderBounds moving (parameter dim)) :
    FineCenters moving dim (fun rows _ => ∀ test, |areaHessian (parameter dim) (roundSection moving rows) 0 test| ≤
      1000 * energySq (parameter dim) (roundSection moving rows) (testField test)) := by
  obtain ⟨accuracy, pos, all⟩ := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 zero_lt_one
  refine ⟨accuracy,pos,?_⟩
  intro rows force ready test
  obtain ⟨_, regular, _, budget⟩ := all rows force ready
  have dimGe : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  exact hessian_zero_bound (div_pos (by norm_num) (by linarith)) regular (fun site h => budget site.1 site.2 h.2) test

end Cartan.FoldedCenterFormContinuity
