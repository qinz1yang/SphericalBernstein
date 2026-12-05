import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Set MeasureTheory

namespace Cartan.PhysicalChamberMassTransfer

private theorem ofReal_integral_le {space : Type*} [MeasurableSpace space]
    (measure : Measure space) (field : space → ℝ) :
    ENNReal.ofReal (∫ point, field point ∂measure) ≤ ∫⁻ point, ENNReal.ofReal (field point) ∂measure := by
  by_cases finite : Integrable field measure
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part finite]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · simp [integral_undef finite]

private theorem interval_le (right : ℝ) (positive : 0 ≤ right) (field : ℝ → ℝ) :
    ENNReal.ofReal (∫ point in (0 : ℝ)..right, field point) ≤
      ∫⁻ point in Ioo 0 right, ENNReal.ofReal (field point) := by
  rw [intervalIntegral.integral_of_le positive, integral_Ioc_eq_integral_Ioo]
  exact ofReal_integral_le _ _

theorem ofReal_chamberIntegral_le (field : Field ℝ) :
    ENNReal.ofReal (chamberIntegral field) ≤ positiveIntegral (Real.pi / 2) (Real.pi / 6) field := by
  apply (interval_le (Real.pi / 2) (by positivity) _).trans
  exact lintegral_mono fun beta => interval_le (Real.pi / 6) (by positivity) (field beta)

open PhysicalChamberForms

theorem calibrated_moments {dim : ℕ} {center : PhysicalCenter} (mass : physicalMass dim center) :
    calibration dim * chamberIntegral (fun beta label => (geometry dim center beta label).density) ≤
      (if dim = 4 then 60 else 42) ∧
    calibration dim * chamberIntegral (fun beta label => let geom := geometry dim center beta label
      geom.density * geom.trace ^ 2) < ((if dim = 4 then 4 else 3) / 10 ^ 12 : ℝ) ^ 2 := by
  have nonneg : 0 ≤ calibration dim := by unfold calibration; split <;> positivity
  have scaled (field : Field ℝ) : ENNReal.ofReal (calibration dim * chamberIntegral field) ≤
      ENNReal.ofReal (calibration dim) * positiveIntegral (Real.pi / 2) (Real.pi / 6) field := by
    rw [ENNReal.ofReal_mul nonneg]
    gcongr
    exact ofReal_chamberIntegral_le field
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff (by split <;> norm_num : (0 : ℝ) ≤ if dim = 4 then 60 else 42)).mp
    exact (scaled _).trans mass.1
  · exact (ENNReal.ofReal_lt_ofReal_iff'.mp ((scaled _).trans_lt mass.2)).1

end Cartan.PhysicalChamberMassTransfer
