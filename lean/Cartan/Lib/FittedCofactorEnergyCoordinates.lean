import Cartan.Lib.FittedTraceSourceCoordinates

noncomputable section

open Set MeasureTheory Real

namespace Cartan.FittedCofactorEnergyCoordinates

def squareCoord (frequency angle : ℝ) := sin (frequency * angle) ^ 2

def squareRate (frequency angle : ℝ) := 2 * frequency * sin (frequency * angle) * cos (frequency * angle)

def squareDensity (data : MovingData) (param radial angular : ℝ) :=
  let coef := cofactorFields data param radial angular
  etaDensity radial angular * (coef.multiplier * coef.numerator.re)^2

def sourceMajorant (data : MovingData) (param beta label : ℝ) :=
  squareRate 1 beta * squareRate 3 label * squareDensity data param (squareCoord 1 beta) (squareCoord 3 label)

private theorem phase {frequency angle : ℝ} (pos : 0 < frequency) (inside : angle ∈ Ioo (0:ℝ) (π/(2*frequency))) :
    frequency * angle ∈ Ioo (0:ℝ) (π/2) := by
  refine ⟨mul_pos pos inside.1,?_⟩
  have top := (lt_div_iff₀ (mul_pos (by norm_num : 0 < (2:ℝ)) pos)).mp inside.2
  linarith

theorem rate_positive {frequency angle : ℝ} (pos : 0 < frequency) (inside : angle ∈ Ioo (0:ℝ) (π/(2*frequency))) :
    0 < squareRate frequency angle := by
  have ph := phase pos inside
  exact mul_pos (mul_pos (mul_pos (by norm_num) pos) (sin_pos_of_pos_of_lt_pi ph.1 (by linarith [ph.2,pi_pos])))
    (cos_pos_of_mem_Ioo ⟨by linarith [ph.1,pi_pos],ph.2⟩)

theorem square_substitution {frequency : ℝ} (pos : 0 < frequency) (field : ℝ → ENNReal) :
    (∫⁻ value in Ioo (0:ℝ) 1, field value) = ∫⁻ angle in Ioo (0:ℝ) (π/(2*frequency)),
      ENNReal.ofReal (squareRate frequency angle) * field (squareCoord frequency angle) := by
  let upper := π/(2*frequency)
  have upperPos : 0 < upper := div_pos pi_pos (mul_pos (by norm_num) pos)
  have deriv (angle : ℝ) : HasDerivAt (squareCoord frequency) (squareRate frequency angle) angle := by
    apply (((hasDerivAt_id angle).const_mul frequency).sin.pow 2).congr_deriv
    dsimp [squareRate]; ring
  have inc : StrictMonoOn (squareCoord frequency) (Icc 0 upper) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun angle _ => (deriv angle).continuousAt.continuousWithinAt)
    intro angle inside
    rw [interior_Icc] at inside
    rw [(deriv angle).deriv]
    exact rate_positive pos inside
  have image := ContinuousOn.image_Ioo_of_strictMonoOn upperPos.le (fun angle _ => (deriv angle).continuousAt.continuousWithinAt) inc
  have last : squareCoord frequency upper = 1 := by
    rw [squareCoord,show frequency * upper = π/2 by dsimp [upper]; field_simp, sin_pi_div_two,one_pow]
  rw [last,show squareCoord frequency 0 = 0 by simp [squareCoord]] at image
  rw [← image,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (fun angle _ => (deriv angle).hasDerivWithinAt) (inc.mono Ioo_subset_Icc_self).injOn]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro angle inside
  dsimp only
  rw [abs_of_pos (rate_positive pos inside)]

theorem energy_source (data : MovingData) (param : ℝ) :
    forcingEnergy data param = ∫⁻ beta in Ioo (0:ℝ) (π/2), ∫⁻ label in Ioo (0:ℝ) (π/6),
      ENNReal.ofReal (sourceMajorant data param beta label) := by
  unfold forcingEnergy positiveIntegral
  change (∫⁻ radial in Ioo (0:ℝ) 1, ∫⁻ angular in Ioo (0:ℝ) 1, ENNReal.ofReal (squareDensity data param radial angular)) = _
  rw [square_substitution (frequency := 1) (by norm_num)]
  norm_num only [mul_one]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro beta hb
  dsimp only
  have radial : 0 < squareRate 1 beta := rate_positive (by norm_num) (by simpa using hb)
  rw [square_substitution (frequency := 3) (by norm_num)]
  norm_num only [show (2:ℝ)*3 = 6 by norm_num]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro label hl
  dsimp only
  have angular : 0 < squareRate 3 label := rate_positive (by norm_num) (by norm_num; exact hl)
  simp only [sourceMajorant,mul_assoc,ENNReal.ofReal_mul radial.le,ENNReal.ofReal_mul angular.le]

end Cartan.FittedCofactorEnergyCoordinates
