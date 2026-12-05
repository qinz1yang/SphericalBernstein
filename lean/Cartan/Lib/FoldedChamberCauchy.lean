import Cartan.Lib.FoldedContactTestIntegral
import Cartan.Proof.angular_forcing_weighted_cauchy

noncomputable section

open Set MeasureTheory

namespace Cartan.FoldedChamberCauchy

open FoldedContactTestIntegral
open CylinderTestJets (stripMeasure)
open Proof.AngularForcingWeightedCauchyAux (sq_integral_le_of_sq_le_mul)

theorem chamber_sq_le {mixed left right : ℝ × ℝ → ℝ}
    (leftInt : Integrable left stripMeasure) (rightInt : Integrable right stripMeasure)
    (leftPos : ∀ᵐ site ∂stripMeasure, 0 ≤ left site)
    (rightPos : ∀ᵐ site ∂stripMeasure, 0 ≤ right site)
    (pointwise : ∀ᵐ site ∂stripMeasure, mixed site ^ 2 ≤ left site * right site) :
    chamber mixed ^ 2 ≤ chamber left * chamber right := by
  let angles := (volume : Measure ℝ).restrict (Ioo 0 (Real.pi / 6))
  have iter (field : ℝ × ℝ → ℝ) : chamber field = ∫ time, ∫ label, field (time,label) ∂angles := by
    unfold chamber
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6), integral_Ioc_eq_integral_Ioo]
    rfl
  rw [iter, iter, iter]
  apply sq_integral_le_of_sq_le_mul leftInt.integral_prod_left rightInt.integral_prod_left
  · exact (Measure.ae_ae_of_ae_prod leftPos).mono fun _ hp => integral_nonneg_of_ae hp
  · exact (Measure.ae_ae_of_ae_prod rightPos).mono fun _ hp => integral_nonneg_of_ae hp
  · filter_upwards [leftInt.prod_right_ae, rightInt.prod_right_ae, Measure.ae_ae_of_ae_prod leftPos,
      Measure.ae_ae_of_ae_prod rightPos, Measure.ae_ae_of_ae_prod pointwise] with time hi hj hp hq hb
    exact sq_integral_le_of_sq_le_mul hi hj hp hq hb

end Cartan.FoldedChamberCauchy
