import Cartan.Lib.CellObservableJets
import Cartan.Lib.CellSchurSquareCompletion
import Cartan.Lib.CylinderCertifiedVariance

noncomputable section

open Matrix

namespace Cartan.CylinderCenteredCellEnergy

open BoundedCellAverages CellSchurMoments CellObservableJets CellSchurSquareCompletion

theorem drift_sq {matrix : SqMat 2} (pos : matrix.PosDef) (gradient linear : Coords 2) :
    (linear ⬝ᵥ gradient) ^ 2 ≤ quadratic matrix gradient * quadratic matrix⁻¹ linear := by
  have polynomial (scalar : ℝ) := inverse_pairing pos (scalar • gradient) linear
  simp only [quadratic, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at polynomial
  rw [dotProduct_comm linear gradient]
  have disc := discrim_le_zero (a := quadratic matrix gradient) (b := -(2 * (gradient ⬝ᵥ linear)))
    (c := quadratic matrix⁻¹ linear) (fun scalar => by unfold quadratic; linarith [polynomial scalar])
  unfold discrim at disc
  linarith

theorem young_from_sq {mean mixed cap tau : ℝ} (nonneg : 0 ≤ tau) (bound : mixed ^ 2 ≤ cap)
    (zero : tau = 0 → cap = 0) : 2 * mean * mixed ≤ tau * mean ^ 2 + cap / tau := by
  rcases nonneg.eq_or_lt with eq | pos
  · have hc := zero eq.symm
    have hz : mixed = 0 := by nlinarith [sq_nonneg mixed]
    simp [← eq, hz]
  · have hy := sq_nonneg (tau * mean - mixed)
    have hs : (2 * mean * mixed - tau * mean ^ 2) ≤ cap / tau := by
      rw [le_div_iff₀ pos]
      nlinarith
    linarith

theorem centered_algebra (cell : Cell .cylinder) (bounds : LocalBounds)
    (height principal drift potential : Observable)
    (hpos : 0 ≤ mean cell principal) (nu_pos : 0 < bounds.variance) (drift_pos : 0 ≤ bounds.driftBound)
    (tau_pos : 0 ≤ bounds.tau) (at_zero : bounds.tau = 0 → bounds.oscillation = 0)
    (eta_le : bounds.eta ≤ 1 - 2 * √(bounds.variance * bounds.driftBound) - bounds.variance * max 0 bounds.upperPot -
      bounds.oscillation ^ 2 * bounds.variance / bounds.tau)
    (variance : mean cell ((height - constant (mean cell height)) ^ 2) ≤ bounds.variance * mean cell principal)
    (drift_bound : mean cell (drift ^ 2) ≤ bounds.driftBound * mean cell principal)
    (osc_bound : mean cell ((potential - constant (mean cell potential)) ^ 2) ≤ bounds.oscillation ^ 2)
    (upper : ∀ point ∈ domain, potential.val point ≤ bounds.upperPot) :
    bounds.eta * mean cell principal + 2 * mean cell height * mean cell drift -
      (mean cell potential + bounds.tau) * (mean cell height) ^ 2 ≤
      mean cell (principal + 2 * height * drift - potential * height ^ 2) := by
  let center := mean cell height
  let fluct := height - constant center
  let potMean := mean cell potential
  let diff := potential - constant potMean
  let total := mean cell principal
  have fluct_zero : mean cell fluct = 0 := by simp [fluct, center]
  have nonneg_sq (obs : Observable) : 0 ≤ mean cell (obs ^ 2) := mean_nonneg cell fun point _ => sq_nonneg _
  have drift_cs := (cauchy_sq cell fluct drift).trans (mul_le_mul variance drift_bound
    (nonneg_sq drift) (mul_nonneg nu_pos.le hpos))
  have sx := Real.sq_sqrt (mul_nonneg nu_pos.le drift_pos)
  have drift_error : -(√(bounds.variance * bounds.driftBound) * total) ≤ mean cell (fluct * drift) := by
    have nn := mul_nonneg (Real.sqrt_nonneg (bounds.variance * bounds.driftBound)) hpos
    have sqb : (mean cell (fluct * drift)) ^ 2 ≤ (√(bounds.variance * bounds.driftBound) * total) ^ 2 := by
      rw [mul_pow, sx]; dsimp [total]; linarith
    exact (abs_le.mp ((sq_le_sq.mp sqb).trans_eq (abs_of_nonneg nn))).1
  have pot_cs := (cauchy_sq cell fluct diff).trans (mul_le_mul variance osc_bound
    (nonneg_sq diff) (mul_nonneg nu_pos.le hpos))
  have mixed := young_from_sq (mean := center) tau_pos pot_cs (fun hz => by simp [at_zero hz])
  have pot_cap : mean cell (potential * fluct ^ 2) ≤ max 0 bounds.upperPot * (bounds.variance * total) := by
    calc
      _ ≤ mean cell ((max 0 bounds.upperPot) • (fluct ^ 2)) := mean_mono cell fun point hp =>
        mul_le_mul_of_nonneg_right ((upper _ hp).trans (le_max_right ..)) (sq_nonneg _)
      _ ≤ _ := by rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left variance (le_max_left ..)
  have formula (obs : Observable) (scalar : ℝ) : mean cell (constant scalar * obs) = scalar * mean cell obs := by
    rw [constant, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have cross : mean cell (fluct * diff) = mean cell (potential * fluct) := by
    simp only [diff, mul_sub, mul_comm fluct potential, mul_comm fluct (constant potMean),
      map_sub, formula, fluct_zero, mul_zero, sub_zero]
  have decompress : height = fluct + constant center := by simp [fluct]
  have expand : principal + 2 * height * drift - potential * height ^ 2 =
      principal + (2 * center) • drift + (2 : ℝ) • (fluct * drift) - potential * fluct ^ 2 -
        (2 * center) • (potential * fluct) - center ^ 2 • potential := by
    rw [decompress]
    simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat, constant]
    ring
  rw [expand]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  rw [cross] at mixed
  have budget := mul_le_mul_of_nonneg_right eta_le hpos
  change _ ≤ total + _ + _ - _ - _ - _
  change _ * total ≤ _ at budget
  change _ ≤ _ + (bounds.variance * total * bounds.oscillation ^ 2) / bounds.tau at mixed
  simp only [div_eq_mul_inv] at mixed budget
  dsimp only [total, center] at *
  linarith only [mixed, budget, pot_cap, drift_error]

theorem centered (cell : Cell .cylinder) (field : Field Form) (bounds : LocalBounds) (height : Field ℝ)
    (regular : regularCoefficients field) (valid : bounds.valid cell field) (smooth : ContDiff ℝ 1 height.uncurry)
    (variance : cell.average (fun time angle => (height time angle - cell.average height) ^ 2) ≤
      bounds.variance * gradientEnergy cell field height) :
    meanModeEnergy bounds cell field height ≤ cellBilinear field cell.weight height height := by
  let gradEnergy := energy regular smooth
  let driftPair : Observable := drift regular ⬝ᵥ grad smooth
  let pot := if bounds.useUpper then constant bounds.upperPot else potential regular
  let raw := potential regular
  let val := heightObs smooth
  have pot_at (point : ℝ × ℝ) : pot.val point = bounds.pot field point.1 point.2 := by
    cases use : bounds.useUpper <;> simp [pot, LocalBounds.pot, use] <;> rfl
  have pair_at (point : ℝ × ℝ) : driftPair.val point = (field point.1 point.2).linear ⬝ᵥ cellGradient height point.1 point.2 := by
    rw [← eval_apply point driftPair]
    simp only [driftPair, dotProduct, map_sum, map_mul]
    rfl
  have nonnegG (point : ℝ × ℝ) (hp : point ∈ domain) : 0 ≤ gradEnergy.val point := by
    rw [energy_at]
    simpa only [quadratic, star_trivial] using (valid.1 point.1 point.2 hp).1.posSemidef.dotProduct_mulVec_nonneg
      (cellGradient height point.1 point.2)
  have Pcap (point : ℝ × ℝ) (hp : point ∈ domain) : pot.val point ≤ bounds.upperPot := by
    rw [pot_at]; unfold LocalBounds.pot; split
    · exact le_rfl
    · exact (valid.1 _ _ hp).2.1
  have raw_le (point : ℝ × ℝ) (hp : point ∈ domain) : raw.val point ≤ pot.val point := by
    rw [pot_at]; unfold LocalBounds.pot; split
    · exact (valid.1 _ _ hp).2.1
    · exact le_rfl
  have hvar : mean cell ((val - constant (mean cell val)) ^ 2) ≤ bounds.variance * mean cell gradEnergy := by
    rw [mean_energy]; simp only [mean_eq, Subalgebra.coe_pow, Pi.pow_apply, Subalgebra.coe_sub, Pi.sub_apply]; exact variance
  have hosc : mean cell ((pot - constant (mean cell pot)) ^ 2) ≤ bounds.oscillation ^ 2 := by
    change mean cell _ ≤ _
    simp only [mean_eq, Subalgebra.coe_pow, Pi.pow_apply, Subalgebra.coe_sub, Pi.sub_apply, pot_at]
    exact valid.2.2.2.2.2.1
  have hdrift : mean cell (driftPair ^ 2) ≤ bounds.driftBound * mean cell gradEnergy := by
    rw [← smul_eq_mul, ← map_smul]
    apply mean_mono
    intro point hp
    change driftPair.val point ^ 2 ≤ bounds.driftBound * gradEnergy.val point
    rw [pair_at, energy_at, mul_comm bounds.driftBound]
    exact (drift_sq (valid.1 _ _ hp).1 _ _).trans (mul_le_mul_of_nonneg_left (valid.1 _ _ hp).2.2.1 (nonnegG _ hp))
  obtain ⟨_, _, hD, hnu, _, _, htau, hz, _, heta, _, _⟩ := valid
  have estimate := centered_algebra cell bounds val gradEnergy driftPair pot (mean_nonneg cell nonnegG)
    hnu hD htau hz heta hvar hdrift hosc Pcap
  let adjusted := gradEnergy + 2 * val * driftPair - raw * val ^ 2
  have compare : mean cell (gradEnergy + 2 * val * driftPair - pot * val ^ 2) ≤ mean cell adjusted :=
    mean_mono cell (fun point hp => sub_le_sub_left (mul_le_mul_of_nonneg_right (raw_le point hp) (sq_nonneg _)) _)
  have eval_at (point : ℝ × ℝ) : adjusted.val point = (field point.1 point.2).eval
      (cellGradient height point.1 point.2) (height point.1 point.2) := by
    change gradEnergy.val point + 2 * val.val point * driftPair.val point - raw.val point * val.val point ^ 2 = _
    rw [energy_at, pair_at]; rfl
  have scaled := mul_le_mul_of_nonneg_left (estimate.trans compare) (weight_pos cell).le
  rw [mean_energy, mean_eq, mean_eq, mean_eq, mean_eq] at scaled
  simp only [pot_at, pair_at, eval_at] at scaled
  rw [diagonal_energy]
  refine le_trans scaled (le_of_eq ?_)
  unfold Cell.average
  field_simp [(weight_pos cell).ne']
  rfl

end Cartan.CylinderCenteredCellEnergy
