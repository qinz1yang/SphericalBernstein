-- Partly adapted from `DeGiorgi/Poincare.lean` of DeGiorgi (Scott Armstrong and Julia Kempe, https://github.com/scottnarmstrong/DeGiorgi, commit 4c1b307, Apache-2.0)
import Mathlib

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Cartan.TraceRegularity.Integral

section Algebra

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [CompleteSpace F]

end Algebra

section NormedDomain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

end NormedDomain

end Cartan.TraceRegularity.Integral

namespace MeasureTheory

private theorem integral_norm_rpow_ball_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [instNontrivial : Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α R : ℝ} (hd : 0 < Module.finrank ℝ E) (hα : -(Module.finrank ℝ E : ℝ) < α)
    (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ α) (Metric.ball 0 R) μ ∧
      (∫ x in Metric.ball 0 R, ‖x‖ ^ α ∂μ) =
        (Module.finrank ℝ E : ℝ) * (μ (Metric.ball 0 1)).toReal *
          R ^ ((Module.finrank ℝ E : ℝ) + α) / ((Module.finrank ℝ E : ℝ) + α) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_one : 1 ≤ d := hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα' : -(d : ℝ) < α := hα
  have hα_finite : -1 < (d : ℝ) - 1 + α := by linarith
  have hα_plus : (0 : ℝ) < (d : ℝ) + α := by linarith
  let f : ℝ → ℝ := fun r => if 0 < r ∧ r < R then r ^ α else 0
  have hsupp : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (d - 1) • f y =
      Set.indicator (Set.Ioo 0 R) (fun y => y ^ ((d : ℝ) - 1 + α)) y := by
    intro y hy
    have hy_pos : 0 < y := hy
    by_cases hlt : y < R
    · have h_in : y ∈ Set.Ioo 0 R := ⟨hy_pos, hlt⟩
      rw [Set.indicator_of_mem h_in]
      have hf_y : f y = y ^ α := by simp [f, hy_pos, hlt]
      rw [show (y ^ (d - 1) • f y) = y ^ (d - 1) * y ^ α by rw [hf_y]; rfl]
      rw [← Real.rpow_natCast y (d - 1), Nat.cast_sub hd_one, ← Real.rpow_add hy_pos]
      push_cast
      ring_nf
    · have h_not_mem : y ∉ Set.Ioo 0 R := fun h => hlt h.2
      rw [Set.indicator_of_notMem h_not_mem]
      have hf_y : f y = 0 := by simp [f, hy_pos, hlt]
      rw [hf_y]
      simp
  have h_int_Ioo : ∫ y in Set.Ioo 0 R, y ^ ((d : ℝ) - 1 + α) ∂volume =
      ∫ y in (0 : ℝ)..R, y ^ ((d : ℝ) - 1 + α) := by
    rw [intervalIntegral.integral_of_le hR.le]
    exact (integral_Ioc_eq_integral_Ioo).symm
  have h_radial : ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • f y =
      R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp]
    rw [setIntegral_indicator measurableSet_Ioo]
    rw [show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    rw [h_int_Ioo, integral_rpow (Or.inl hα_finite)]
    rw [show ((d : ℝ) - 1 + α) + 1 = (d : ℝ) + α by ring]
    rw [show (0 : ℝ) ^ ((d : ℝ) + α) = 0 from Real.zero_rpow hα_plus.ne']
    ring
  have h_radial_integrable : IntegrableOn (fun y : ℝ => y ^ (d - 1) • f y) (Set.Ioi 0) := by
    refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_ |>.integrableOn.congr_fun (fun y hy => (hsupp y hy).symm) measurableSet_Ioi
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr hα_finite
  have h_conv : ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ α ∂μ = ∫ x : E, f (‖x‖) ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    have hmeas0 : μ ({(0 : E)}) = 0 := measure_singleton _
    have hae : ∀ᵐ x ∂μ, x ≠ (0 : E) := compl_mem_ae_iff.mpr hmeas0
    filter_upwards [hae] with x hx
    simp only [f, Set.indicator, Metric.mem_ball, dist_zero_right]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    by_cases hlt : ‖x‖ < R
    · rw [ite_eq_left hlt, ite_eq_left (show 0 < ‖x‖ ∧ ‖x‖ < R from ⟨hpos, hlt⟩)]
    · rw [ite_eq_right hlt, ite_eq_right (show ¬ (0 < ‖x‖ ∧ ‖x‖ < R) from fun h => hlt h.2)]
  have hae_ball : (fun x : E => f (‖x‖)) =ᵐ[μ.restrict (Metric.ball 0 R)]
      (fun x : E => ‖x‖ ^ α) := by
    have hzero : ∀ᵐ x ∂(μ.restrict (Metric.ball 0 R)), x ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))
    filter_upwards [ae_restrict_mem measurableSet_ball, hzero] with x hx hx0
    have hxlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    simp [f, hpos, hxlt]
  constructor
  · exact ((integrableOn_fun_norm_addHaar (μ := μ) (f := f) (r := R)).mpr
      (by simpa only [d] using h_radial_integrable.mono_set Set.Ioo_subset_Ioi_self)).congr_fun_ae hae_ball
  · calc
      ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ α ∂μ = ∫ x : E, f (‖x‖) ∂μ := h_conv
      _ = d • (μ : Measure E).real (Metric.ball 0 1) •
          ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • f y :=
        integral_fun_norm_addHaar (μ := μ) f
      _ = (Module.finrank ℝ E : ℝ) * (μ (Metric.ball 0 1)).toReal *
          R ^ ((Module.finrank ℝ E : ℝ) + α) / ((Module.finrank ℝ E : ℝ) + α) := by
        rw [h_radial]
        simp only [Measure.real, nsmul_eq_mul, smul_eq_mul]
        ring

theorem integral_norm_rpow_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α R : ℝ} (hd : 0 < Module.finrank ℝ E) (hα : -(Module.finrank ℝ E : ℝ) < α)
    (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ α) (Metric.ball 0 R) μ ∧
      (∫ x in Metric.ball 0 R, ‖x‖ ^ α ∂μ) =
        (Module.finrank ℝ E : ℝ) * (μ (Metric.ball 0 1)).toReal *
          R ^ ((Module.finrank ℝ E : ℝ) + α) / ((Module.finrank ℝ E : ℝ) + α) :=
  integral_norm_rpow_ball_aux (E := E) (μ := μ)
    (instNontrivial := Module.nontrivial_of_finrank_pos hd) hd hα hR

end MeasureTheory
