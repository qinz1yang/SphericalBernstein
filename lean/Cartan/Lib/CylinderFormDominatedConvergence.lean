import Cartan.Lib.CylinderTestJets
import Cartan.Lib.ChamberFocalProfiles

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ContDiff
open Cartan.CylinderTestJets Cartan.ChamberFocalProfiles

namespace Cartan.CylinderFormDominatedConvergence

private theorem local_majorant {moving : MovingData} {param shift : ℝ} (hp : 0 ≤ param)
    (control : MovingWindowForms.coefficientControl moving param shift) (r k : ℝ) (hk : 0 ≤ k) :
    ∃ major : Plane → ℝ, Integrable major stripMeasure ∧ ∀ p ∈ strip, ∀ j : Jet,
      (r < |p.1| → j = 0) → ‖j‖ ≤ k * angularEnvelope width p.2 →
      ‖density moving param shift p j‖ ≤ major p := by
  classical
  obtain ⟨b, hb, hcoeff⟩ := control.2
  let window := Icc (-r) r
  obtain ⟨mass, hmass⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (mass_continuous hp).continuousOn
  obtain ⟨rate, hrate⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (rate_continuous param).continuousOn
  let constant := mass * b * (rate^2 + 2) * k^2
  let major := fun p : Plane => window.indicator (fun _ => constant) p.1 *
    (cos (3*p.2) * (angularEnvelope width p.2)^2)
  have hi : Integrable (window.indicator (fun _ => constant)) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_ne_top)
  refine ⟨major, hi.mul_prod integrable_angularEnvelope, fun p hin j tail bound => ?_⟩
  by_cases hw : p.1 ∈ window
  · have hm := hmass _ hw
    have hr := hrate _ hw
    have hcos : 0 ≤ cos (3 * p.2) := cos_nonneg_of_mem_Icc (by
      obtain ⟨_, lo, hi⟩ := hin; change p.2 < π / 6 at hi; constructor <;> linarith [pi_pos])
    let gain := k * angularEnvelope width p.2
    have hgain : 0 ≤ gain := mul_nonneg hk (zero_le_one.trans (angularEnvelope_one_le hin.2.2.le))
    have hj (i : Fin 3) : |j i| ≤ gain := (norm_le_pi_norm j i).trans bound
    have hs (i : Fin 3) : j i ^ 2 ≤ gain ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hj i) 2
    have hv : (timeRate param p.1 * j 1)^2 ≤ (rate * gain)^2 := by
      have hh := mul_le_mul hr (hj 1) (abs_nonneg _) ((norm_nonneg _).trans hr)
      rw [Real.norm_eq_abs, ← abs_mul] at hh
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    have he := hcoeff p.1 p.2 hin.2 ![timeRate param p.1 * j 1, j 2] (j 0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at he
    have hquad : (timeRate param p.1 * j 1)^2 + j 2^2 + j 0^2 ≤ (rate^2 + 2) * gain^2 := by
      nlinarith only [hv, hs 2, hs 0]
    have hh := he.trans (mul_le_mul_of_nonneg_left hquad hb)
    rw [density, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hcos]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hm hcos) hh (abs_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hm) hcos)
    apply hprod.trans_eq
    simp only [major, indicator_of_mem hw, constant, gain]; ring
  · have hout : r < |p.1| := by by_contra! hh; exact hw (abs_le.mp hh)
    rw [tail hout]
    simp [density, Form.eval, quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two, major, hw]

theorem normalized_tendsto {moving : MovingData} {param shift : ℝ} (hp : 0 ≤ param)
    (control : MovingWindowForms.coefficientControl moving param shift) (seq : ℕ → Plane → ℝ)
    (height : Plane → ℝ) (smooth : ∀ n, ContDiff ℝ ∞ (seq n)) (radius bound : ℝ) (hb : 0 ≤ bound)
    (tail : ∀ n p, radius < |p.1| → jet (seq n) p = 0)
    (uniform : ∀ n p, p ∈ strip → ‖jet (seq n) p‖ ≤ bound * angularEnvelope width p.2)
    (limit : ∀ᵐ p ∂stripMeasure, Tendsto (fun n => jet (seq n) p) atTop (𝓝 (jet height p))) :
    Tendsto (fun n => normalized moving param shift (seq n)) atTop (𝓝 (normalized moving param shift height)) := by
  obtain ⟨major, hi, hmajor⟩ := local_majorant hp control radius bound hb
  let energy := fun (f : Plane → ℝ) p => density moving param shift p (jet f p)
  have hm (n : ℕ) : AEStronglyMeasurable (energy (seq n)) stripMeasure :=
    density_measurable hp control (jet_measurable (smooth n).continuous
      (Eventually.of_forall fun p => ((smooth n).differentiable (by simp)).differentiableAt))
  have hbound (n : ℕ) : ∀ᵐ p ∂stripMeasure, ‖energy (seq n) p‖ ≤ major p :=
    ae_mem_strip.mono fun p h => hmajor p h _ (tail n p) (uniform n p h)
  have hl : ∀ᵐ p ∂stripMeasure, Tendsto (fun n => energy (seq n) p) atTop (𝓝 (energy height p)) :=
    limit.mono fun p h => ((density_continuous moving param shift p).tendsto _).comp h
  have hlimint : Integrable (energy height) stripMeasure := by
    apply hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl)
    filter_upwards [ae_all_iff.mpr hbound, hl] with p hp hh
    exact le_of_tendsto hh.norm (Eventually.of_forall hp)
  have hi' (n : ℕ) : Integrable (energy (seq n)) stripMeasure := hi.mono' (hm n) (hbound n)
  simp_rw [normalized_eq_integral (hi' _), normalized_eq_integral hlimint]
  exact tendsto_integral_of_dominated_convergence major hm hi hbound hl

end Cartan.CylinderFormDominatedConvergence
