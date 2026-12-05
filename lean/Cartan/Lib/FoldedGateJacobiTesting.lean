import Cartan.Lib.FoldedEnergyTesting

noncomputable section

open MeasureTheory

namespace Cartan.FoldedGateJacobiTesting

open Folded SharpContinuation FoldedEnergyTesting

def areaPairing (param : ℝ) (sectionMap : Field (Vec 4)) (height speed : Field ℝ)
    (test : chamberTests) : ℝ :=
  deriv (fun amp : ℝ => firstVariation param sectionMap (height + amp • speed) test) 0

def volumePairing (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (axis : Vec dim) (height speed : Field ℝ) (test : chamberTests) : ℝ :=
  let param := parameter dim
  ∫ logq : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6),
    let slice := measureSlice (sectionSlice sectionMap) param logq label
    let rate := deriv (fun amp => volumeError param sectionMap force axis ![logq, label, amp, 0, 0, 0])
      (height logq label)
    timeWeight param logq / timeRate param logq * (3 * Real.cos (3 * label)) * slice.jac *
      rate * speed logq label * testField test logq label

def traceResidual (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ)
    (time : ℝ) (axis : Vec dim) (beta label : ℝ) (height : Field ℝ) : ℝ :=
  let graph := physicalAngularGraph (parameter dim) sectionMap height
  (physicalGeometry dim graph beta label).trace - (1 - time) * force (meridianPoint axis (graph beta label))

private theorem slopeSq_smul (param : ℝ) (sectionMap : Field (Vec 4)) (speed : Field ℝ)
    (scale logq label : ℝ) : slopeSq param sectionMap (scale • speed) logq label =
      scale ^ 2 * slopeSq param sectionMap speed logq label := by
  have partialRule (axis : Fin 2) : derivAxis axis (scale • speed) logq label =
      scale * derivAxis axis speed logq label := by
    unfold derivAxis
    split <;> exact deriv_const_mul_field scale
  unfold slopeSq
  rw [partialRule 0, partialRule 1]
  ring

theorem exists_closedJet_smul {param : ℝ} {sectionMap : Field (Vec 4)} {speed : Field ℝ}
    {bound : ℝ} (jet : JetBound param sectionMap speed bound bound) :
    ∃ scale : ℝ, 0 < scale ∧ ClosedJet param sectionMap (scale • speed) := by
  let scale : ℝ := (1 / 2 ^ 23) / (|bound| + 1)
  have positive : 0 < scale := by dsimp [scale]; positivity
  have cap : scale * bound ≤ 1 / 2 ^ 23 := calc
    scale * bound ≤ scale * (|bound| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self bound]) positive.le
    _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨scale, positive, ?_, ?_⟩
  · intro logq label inside
    change |scale * speed logq label| ≤ _
    rw [abs_mul, abs_of_pos positive]
    exact (mul_le_mul_of_nonneg_left (jet.1 logq label inside) positive.le).trans cap
  · intro logq label inside
    rw [slopeSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq positive.le]
    exact ((mul_le_mul_of_nonneg_left (jet.2 logq label inside) positive.le).trans cap).trans (by norm_num)

theorem zero_rate_smul {residual : Field ℝ → ℝ} {height speed : Field ℝ} (scale : ℝ)
    (rate : HasDerivAt (fun amp : ℝ => residual (height + amp • speed)) 0 0) :
    HasDerivAt (fun amp : ℝ => residual (height + amp • (scale • speed))) 0 0 := by
  simpa only [Function.comp_def, zero_mul, mul_smul] using
    rate.comp_of_eq 0 (hasDerivAt_mul_const scale) (zero_mul scale).symm

end Cartan.FoldedGateJacobiTesting
