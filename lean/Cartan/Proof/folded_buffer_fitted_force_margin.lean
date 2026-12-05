import Cartan.Spec.folded_buffer_fitted_force_margin
import Cartan.Lib.FoldedFittedZeroHeight
import Cartan.Lib.FoldedForceNormalizedLink
import Cartan.Lib.FoldedForceRealCertificate
import Cartan.Lib.SeedChamberGeometry

noncomputable section

namespace Cartan.Proof

open Folded FoldedAngularSpliceAssembly FoldedContactNormalVariation FoldedFittedForceSampling

theorem folded_buffer_fitted_force_margin : Cartan.Spec.folded_buffer_fitted_force_margin := by
  intro moving dim large param force tube cylinder fitted
  obtain ⟨scalar, gradient, nonneg, _, margin, _, certificate⟩ := force.2
  refine ⟨2 * scalar, margin, ?_⟩
  intro time _ label chamber angle small
  let beta := sourceBeta moving param time label
  let compact := compactPoint moving param
  let physical := dilatedSection param compact
  let factor := √(1 - compact beta label 2 ^ 2) /
    √(1 - (1 - param) * (compactNormal compact beta label 2) ^ 2)
  let jacobian := ratio param fitted time label angle
  let value := √(Real.sin beta ^ 2 * Real.sin (3 * label) ^ 2) *
    strippedTrace moving param (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2)
  have dimPos : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr dimPos)
  have dimScale : (dim - 1 : ℕ) * param = 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dim), Nat.cast_one]
    change ((dim : ℝ) - 1) * (3 / ((dim : ℝ) - 1)) = 3
    field_simp [(sub_pos.mpr dimPos).ne']
  have inside : interior beta label := ⟨source_interior tube time label, chamber⟩
  have fittedField : fitted = compact := funext₂ (FittedSquareLevels.fitted_compact moving param)
  have selected : sectionBeta fitted time label = beta := fitted_beta moving param time label
  have centerEq : center param fitted time label = physical beta label := by
    unfold center
    rw [selected, fittedField]
  have traceEq : graphTrace dim fitted 0 time label = (physicalGeometry dim physical beta label).trace := by
    change (physicalGeometry dim (physicalAngularGraph param fitted 0) (sectionBeta fitted time label) label).trace = _
    rw [selected]
    have agree := SeedChamberGeometry.geometry_eq (fun source angular site =>
      FoldedFittedZeroHeight.graph_on_interior positive tube (beta := source) (label := angular) site) dim inside
    change physicalGeometry dim (physicalAngularGraph param fitted 0) beta label =
      physicalGeometry dim (dilatedSection param fitted) beta label at agree
    rw [agree, fittedField]
  have frozen : FoldedSlabPrescribedForce.frozenForce dim fitted time label angle =
      (√(1 - physical beta label 2 ^ 2) * (physicalGeometry dim physical beta label).trace) / jacobian := by
    change ((√(1 - center param fitted time label 2 ^ 2) * ratio param fitted time label 0) *
      graphTrace dim fitted 0 time label) / jacobian = _
    rw [centerEq, traceEq, show ratio param fitted time label 0 = 1 by simp [ratio], mul_one]
  rw [frozen]
  have regular := FittedTraceSourceCoordinates.regular tube inside
  have transport := FoldedForceNormalizedLink.converted_trace dim compact beta label positive dimScale
    (FittedTraceSourceCoordinates.unit tube beta label) regular (FittedTraceSourceCoordinates.sine_data inside.1).1
  rcases transport with flat | ⟨mass, transported⟩
  · rw [show (physicalGeometry dim physical beta label).trace = 0 from flat, mul_zero, zero_div, abs_zero]
    exact mul_nonneg (by norm_num) nonneg
  · have point := FittedTraceSourceCoordinates.point_data tube inside
    have ray := FoldedForceRealCertificate.certificate_eq inside regular point.1.ne' point.2 mass
    have density : √(1 - physical beta label 2 ^ 2) * (physicalGeometry dim physical beta label).trace =
        factor * value := by
      change value = _ at ray
      rw [ray]
      exact transported
    let coord : Coords 6 := ![time, label, angle, 0, 0, 0]
    have multiplier : conversion moving param true coord = factor / jacobian := by
      dsimp only [jacobian, ratio, fitted]
      rw [FoldedFittedCenterHessian.fitted_slice] <;> rfl
    have converted : factor * value / jacobian = conversion moving param true coord * value := by
      rw [multiplier]
      ring
    rw [density, converted]
    exact ((cylinder.conversion time label angle chamber (small.trans (by norm_num)) true value 0 0).1).trans
      (mul_le_mul_of_nonneg_left (certificate _ _ (FittedTraceSourceCoordinates.source_square inside)).1 (by norm_num))

end Cartan.Proof
