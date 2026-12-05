import Cartan.Spec.folded_fitted_source_trace_density_margin
import Cartan.Lib.FittedTraceDilationLaw

noncomputable section

namespace Cartan.Proof

open Folded FittedTraceCofactorFrame FittedTraceRealCofactors FittedTraceDilationJets
open FittedTraceDilationLaw FittedTraceSphericalFrame FittedTraceSourceCoordinates
open scoped InnerProductSpace

theorem folded_fitted_source_trace_density_margin : Cartan.Spec.folded_fitted_source_trace_density_margin := by
  intro data dim lower param force tube cylinder
  obtain ⟨scalar, gradient, nonneg, _, margin, _, certificate⟩ := force.2
  refine ⟨2 * scalar, margin, ?_⟩
  intro beta label inside
  let points := compactPoint data param
  let physical := dilatedSection param points
  let length := ‖FoldedMeridianUndilation.stretch (√param)⁻¹ (points beta label)‖
  let normal := coneNormal points beta label
  let spherical := coneNormal physical beta label
  let numerator := traceNumerator dim (physical beta label) spherical (tangent physical beta label) (secondJet physical beta label)
  let value := √(Real.sin beta ^ 2 * Real.sin (3 * label) ^ 2) * strippedTrace data param (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2)
  have fitted : roundSection data (fittedRows data param) = points := funext₂ (FittedSquareLevels.fitted_compact data param)
  rw [fitted]
  change |√(1 - physical beta label 2 ^ 2) * (physicalGeometry dim physical beta label).trace| ≤ 2 * scalar
  have hr := (sine_data inside.1).1
  by_cases hz : spherical = 0
  · rw [physical_trace_zero dim hr hz, mul_zero, abs_zero]; linarith only [nonneg]
  have hn : ‖spherical‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have dimPos : (0 : ℝ) < (dim : ℝ) - 1 := by exact_mod_cast (show (1 : ℝ) < dim by exact_mod_cast (show 1 < dim by omega)) |> sub_pos.mpr
  have hp : 0 < param := div_pos (by norm_num) dimPos
  have hs := Real.sqrt_pos.mpr hp
  have dimScale : (dim - 1 : ℕ) * (√param) ^ 2 = (3 : ℝ) := by
    rw [Real.sq_sqrt hp.le, Nat.cast_sub (by omega : 1 ≤ dim), Nat.cast_one]
    change ((dim : ℝ) - 1) * (3 / ((dim : ℝ) - 1)) = 3
    field_simp [dimPos.ne']
  obtain ⟨hl, sphereUnit, perp, frame⟩ := physical_frame hp (points := points) (unit tube) (site := (beta,label))
    (regular tube inside) hr.ne'
  change 0 < length at hl
  have ns : normal = length ^ 3 • dualStretch (√param) spherical := gauge_normal frame
  obtain ⟨hw,hc,hf⟩ := normal_factor hs hl hn ns
  rw [Real.sq_sqrt hp.le] at hw hf
  have stripped : value = defect param points beta label := stripped_eq tube inside hw.ne' hc
  have identity := gauge_defect (dim := dim) frame hs hl dimScale sphereUnit perp hn
  rw [Real.sq_sqrt hp.le] at identity
  have v : value = length ^ 2 * √param * numerator / ‖normal‖ := by
    rw [stripped,defect]; exact congrArg (· / ‖normal‖) identity
  have r : √(1 - points beta label 2 ^ 2) = length * √(1 - physical beta label 2 ^ 2) :=
    radius_eq frame hl (unit tube beta label) sphereUnit
  have trace : (physicalGeometry dim physical beta label).trace = numerator / ‖spherical‖ :=
    physical_trace dim hr sphereUnit perp hn
  obtain ⟨time,recovers⟩ := recover tube inside
  let coord : Coords 6 := ![time,label,0,0,0,0]
  have mult : conversion data param true coord =
      (length * √(1 - physical beta label 2 ^ 2)) / (length ^ 3 * √param * ‖spherical‖ / ‖normal‖) := by
    rw [conversion_at_source recovers,normal_direction hr]
    change √(1 - points beta label 2 ^ 2) / √(1 - (1 - param) * (direction normal 2) ^ 2) = _
    rw [r,hf]
  have law : √(1 - physical beta label 2 ^ 2) * (physicalGeometry dim physical beta label).trace =
      conversion data param true coord * value := by
    rw [trace,mult,v]; field_simp [hn,hc,hl.ne',hs.ne'] <;> ring
  rw [law]
  exact ((cylinder.conversion time label 0 inside.2 (by norm_num) true value 0 0).1).trans
    (mul_le_mul_of_nonneg_left (certificate _ _ (source_square inside)).1 (by norm_num))

end Cartan.Proof
