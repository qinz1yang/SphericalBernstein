import Cartan.Lib.ScalarSchauderForms

noncomputable section

open InnerProductSpace
open scoped ContDiff

namespace Cartan.EuclideanGraphSlopeEnergy

open DivergenceJets

variable {dim : ℕ}

def factor (slope : Space dim) : ℝ := Real.sqrt (1 + ‖slope‖ ^ 2)

def flux (slope : Space dim) : Space dim := (factor slope)⁻¹ • slope

def energy (form : LineJet dim) : ℝ := factor (lineGradient form)

theorem factor_pos (slope : Space dim) : 0 < factor slope := Real.sqrt_pos.2 (by positivity)

theorem factor_sq (slope : Space dim) : factor slope ^ 2 = 1 + ‖slope‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem factor_smooth : ContDiff ℝ ∞ (factor (dim := dim)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ (E := Space dim))).sqrt (fun _ => by positivity)

theorem flux_smooth : ContDiff ℝ ∞ (flux (dim := dim)) :=
  (factor_smooth.inv (fun _ => (factor_pos _).ne')).smul contDiff_id

theorem energy_smooth : ContDiff ℝ ∞ (energy (dim := dim)) := factor_smooth.comp lineGradient.contDiff

theorem factor_deriv (slope vec : Space dim) :
    fderiv ℝ factor slope vec = (factor slope)⁻¹ * inner ℝ slope vec := by
  have deriv := (((hasStrictFDerivAt_norm_sq slope).hasFDerivAt).const_add 1).sqrt (by positivity)
  change fderiv ℝ (fun pos : Space dim => Real.sqrt (1 + ‖pos‖ ^ 2)) slope vec = _
  rw [deriv.fderiv]
  simp [factor, innerSL_apply_apply, two_smul]
  ring

theorem flux_deriv (slope vec : Space dim) :
    fderiv ℝ flux slope vec = (factor slope)⁻¹ • vec -
      ((factor slope)⁻¹ ^ 3 * inner ℝ slope vec) • slope := by
  have pos := factor_pos slope
  have invDeriv := (hasDerivAt_inv pos.ne').comp_hasFDerivAt slope
    ((factor_smooth.differentiable (by simp) slope).hasFDerivAt)
  have deriv := invDeriv.smul (hasFDerivAt_id slope (𝕜 := ℝ))
  change fderiv ℝ (((fun value : ℝ => value⁻¹) ∘ factor (dim := dim)) • (id : Space dim → Space dim)) slope vec = _
  rw [deriv.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    id_eq, Function.comp_apply, factor_deriv, smul_eq_mul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

theorem flux_elliptic {bound : ℝ} {slope : Space dim} (small : ‖slope‖ ≤ bound) (vec : Space dim) :
    (Real.sqrt (1 + bound ^ 2))⁻¹ ^ 3 * ‖vec‖ ^ 2 ≤ inner ℝ (fderiv ℝ flux slope vec) vec := by
  have pos := factor_pos slope
  have boundPos : 0 < Real.sqrt (1 + bound ^ 2) := by positivity
  have factorLe : factor slope ≤ Real.sqrt (1 + bound ^ 2) := by unfold factor; gcongr
  have compare : (Real.sqrt (1 + bound ^ 2))⁻¹ ^ 3 ≤ (factor slope)⁻¹ ^ 3 := by gcongr
  apply (mul_le_mul_of_nonneg_right compare (sq_nonneg ‖vec‖)).trans
  rw [flux_deriv, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm slope vec) 2
  rw [sq_abs, mul_pow] at cs
  have lower : ‖vec‖ ^ 2 ≤ factor slope ^ 2 * ‖vec‖ ^ 2 - (inner ℝ slope vec) ^ 2 := by
    rw [factor_sq]
    linarith
  calc
    _ ≤ (factor slope)⁻¹ ^ 3 * (factor slope ^ 2 * ‖vec‖ ^ 2 - (inner ℝ slope vec) ^ 2) := by gcongr
    _ = _ := by field_simp

theorem energy_first (form direction : LineJet dim) : fderiv ℝ energy form direction =
    inner ℝ (flux (lineGradient form)) (lineGradient direction) := by
  change fderiv ℝ (factor ∘ lineGradient) form direction = _
  rw [fderiv_comp form (factor_smooth.differentiable (by simp) _) lineGradient.differentiableAt,
    ContinuousLinearMap.comp_apply, lineGradient.fderiv, factor_deriv, flux, real_inner_smul_left]

theorem energy_second (form direction : LineJet dim) : fderiv ℝ (fderiv ℝ energy) form direction direction =
    inner ℝ (fderiv ℝ flux (lineGradient form) (lineGradient direction)) (lineGradient direction) := by
  let evalForm := ContinuousLinearMap.apply ℝ ℝ direction
  let evalInner := innerSL ℝ (lineGradient direction)
  have same : evalForm ∘ fderiv ℝ energy = evalInner ∘ (flux ∘ lineGradient) := by
    funext pos
    exact (energy_first pos direction).trans (real_inner_comm ..)
  have deriv := congrArg (fun field : LineJet dim → ℝ => fderiv ℝ field form direction) same
  rw [fderiv_comp form evalForm.differentiableAt ((energy_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _),
    fderiv_comp form evalInner.differentiableAt ((flux_smooth.differentiable (by simp) _).comp form lineGradient.differentiableAt),
    fderiv_comp form (flux_smooth.differentiable (by simp) _) lineGradient.differentiableAt,
    evalForm.fderiv, evalInner.fderiv, lineGradient.fderiv] at deriv
  change fderiv ℝ (fderiv ℝ energy) form direction direction = inner ℝ (lineGradient direction)
    (fderiv ℝ flux (lineGradient form) (lineGradient direction)) at deriv
  exact deriv.trans (real_inner_comm ..)

end Cartan.EuclideanGraphSlopeEnergy
