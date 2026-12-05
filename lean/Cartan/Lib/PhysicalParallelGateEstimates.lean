import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open Real Set
open scoped ContDiff

namespace Cartan.PhysicalParallelGateEstimates

open PhysicalDistanceMassForms

variable {size : ℕ} {curv : Fin size → ℝ} {jet : Jet size}

theorem factor_bounds (potential : fiberPotential curv ≤ 4393) {height : ℝ} (short : |height| ≤ 1 / 320000)
    (index : Fin size) : parallelFactor curv height index ∈ Icc (999 / 1000 : ℝ) (1001 / 1000) := by
  have sqCurv : curv index ^ 2 ≤ ∑ slot, curv slot ^ 2 :=
    Finset.single_le_sum (fun slot _ => sq_nonneg (curv slot)) (Finset.mem_univ index)
  unfold fiberPotential at potential
  have kBound : |curv index| ≤ 67 := by nlinarith [sq_abs (curv index), Nat.cast_nonneg (α := ℝ) size]
  have sine : |sin height| ≤ 1 / 320000 := abs_sin_le_abs.trans short
  have product := mul_le_mul kBound sine (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 67)
  rw [← abs_mul] at product
  have square := pow_le_pow_left₀ (abs_nonneg _) short 2
  rw [sq_abs] at square
  unfold parallelFactor
  constructor <;> linarith only [(abs_le.mp product).1, (abs_le.mp product).2, square,
    one_sub_sq_div_two_le_cos (x := height), cos_le_one height]

theorem short_area_smooth (potential : fiberPotential curv ≤ 4393) (short : |jet.1| ≤ 1 / 320000) :
    ContDiffAt ℝ ∞ (areaRatio curv) jet := by
  have factor (slot : Fin size) : ContDiff ℝ ∞ (fun arg : Jet size => parallelFactor curv arg.1 slot) := by
    unfold parallelFactor; fun_prop
  have positive (slot : Fin size) : 0 < parallelFactor curv jet.1 slot :=
    lt_of_lt_of_le (by norm_num) (factor_bounds potential short slot).1
  have comp (slot : Fin size) : ContDiff ℝ ∞ (fun arg : Jet size => arg.2.ofLp slot) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin size) slot).contDiff.comp contDiff_snd
  have square : ContDiffAt ℝ ∞ (parallelSlopeSquare curv) jet :=
    ContDiffAt.sum fun slot _ => (((comp slot).contDiffAt.div (factor slot).contDiffAt (positive slot).ne').pow 2)
  have nonneg : 0 ≤ parallelSlopeSquare curv jet := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (contDiffAt_prod fun slot _ => (factor slot).contDiffAt).mul
    ((contDiffAt_const.add square).sqrt (show (1 : ℝ) + parallelSlopeSquare curv jet ≠ 0 by linarith))

theorem slope_comparison (potential : fiberPotential curv ≤ 4393) (short : |jet.1| ≤ 1 / 320000) :
    ‖jet.2‖ ^ 2 ≤ (1001 / 1000 : ℝ) ^ 2 * parallelSlopeSquare curv jet ∧
    parallelSlopeSquare curv jet ≤ (1000 / 999 : ℝ) ^ 2 * ‖jet.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [parallelSlopeSquare, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro slot _
  all_goals
    obtain ⟨lower, upper⟩ := factor_bounds potential short slot
    let fac := parallelFactor curv jet.1 slot
    have pos : 0 < fac := lt_of_lt_of_le (by norm_num) lower
    have relation : jet.2 slot = (jet.2.ofLp slot / fac) * fac := (div_mul_cancel₀ _ pos.ne').symm
  · calc
      _ = (jet.2.ofLp slot / fac) ^ 2 * fac ^ 2 := congrArg (· ^ 2) relation |>.trans (mul_pow ..)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le upper 2) (sq_nonneg _)
  · have invBound : fac⁻¹ ≤ 1000 / 999 := by
      rw [inv_le_comm₀ pos (by norm_num)]; norm_num; exact lower
    change (jet.2.ofLp slot / fac) ^ 2 ≤ _
    rw [div_eq_mul_inv, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr pos.le) invBound 2) (sq_nonneg _)

theorem normalized_gate (potential : fiberPotential curv ≤ 4393) (short : |jet.1| ≤ 1 / 320000)
    (gate : gaugeSquare curv jet ≤ (1 / 2000 : ℝ) ^ 2) :
    parallelSlopeSquare curv jet ≤ 1 / 1000000 ∧
      ‖jet.2‖ ^ 2 + fiberPotential curv * jet.1 ^ 2 < (1 / 1995 : ℝ) ^ 2 := by
  let slope := parallelSlopeSquare curv jet
  let tangent := slope / (1 + slope)
  have nonneg : 0 ≤ slope := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have pos : 0 < 1 + slope := by linarith
  have tangPos : 0 ≤ tangent := div_nonneg nonneg pos.le
  change tangent + (160 * jet.1) ^ 2 ≤ _ at gate
  have small : tangent ≤ (1 / 2000 : ℝ) ^ 2 := by linarith only [gate, sq_nonneg (160 * jet.1)]
  have boundSlope : slope ≤ 1 / 1000000 := by
    have hh := (div_le_iff₀ pos).mp small
    linarith only [hh]
  refine ⟨boundSlope, ?_⟩
  have factor : (1001 / 1000 : ℝ) ^ 2 * (1 + slope) ≤ 251 / 250 := by linarith only [boundSlope]
  have converted : ‖jet.2‖ ^ 2 ≤ (251 / 250 : ℝ) * tangent := by
    apply (slope_comparison potential short).1.trans
    change _ * slope ≤ _
    have cancel : (1 + slope) * tangent = slope := mul_div_cancel₀ _ pos.ne'
    calc _ = ((1001 / 1000 : ℝ) ^ 2 * (1 + slope)) * tangent := by rw [mul_assoc, cancel]
         _ ≤ _ := mul_le_mul_of_nonneg_right factor tangPos
  have zeroth := mul_le_mul_of_nonneg_right potential (sq_nonneg jet.1)
  linarith only [converted, gate, zeroth, sq_nonneg jet.1]

theorem ratio_gauge_bound (sizeBound : size ≤ 10) (potential : fiberPotential curv ≤ 4393)
    (short : |jet.1| ≤ 1 / 320000) (gate : gaugeSquare curv jet ≤ (1 / 2000 : ℝ) ^ 2) :
    areaRatio curv jet * gaugeSquare curv jet ≤ (33 / 32 : ℝ) *
      ((1000 / 999 : ℝ) ^ 2 * ‖jet.2‖ ^ 2 + 160 ^ 2 * jet.1 ^ 2) := by
  let slope := parallelSlopeSquare curv jet
  have nonneg : 0 ≤ slope := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have slopeBound := (normalized_gate potential short gate).1
  have jacobian : (∏ slot, parallelFactor curv jet.1 slot) ≤ (1001 / 1000 : ℝ) ^ 10 := calc
    _ ≤ ∏ _ : Fin size, (1001 / 1000 : ℝ) := Finset.prod_le_prod₀
      (fun slot _ => (show (0 : ℝ) ≤ 999 / 1000 by norm_num).trans (factor_bounds potential short slot).1)
      (fun slot _ => (factor_bounds potential short slot).2)
    _ ≤ _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr <;> norm_num
  have rootBound : √(1 + slope) ≤ 1001 / 1000 := by
    apply (Real.sqrt_le_iff).mpr; constructor <;> linarith only [slopeBound, (show slope = parallelSlopeSquare curv jet from rfl)]
  have ratio : areaRatio curv jet ≤ 33 / 32 :=
    (mul_le_mul jacobian rootBound (sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  have tg : slope / (1 + slope) ≤ slope := div_le_self nonneg (by linarith)
  have gaugeNonneg : 0 ≤ gaugeSquare curv jet := add_nonneg (div_nonneg nonneg (by linarith : 0 ≤ 1 + slope)) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_right ratio gaugeNonneg).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold gaugeSquare
  rw [mul_pow]
  exact add_le_add (tg.trans (slope_comparison potential short).2) le_rfl

end Cartan.PhysicalParallelGateEstimates
