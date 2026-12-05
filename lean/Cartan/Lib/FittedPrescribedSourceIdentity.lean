import Cartan.Lib.FittedTraceDilationLaw
import Cartan.Lib.FittedSourceTraceFrame
import Cartan.Lib.FoldedSlabPhysicalJets
import Cartan.Lib.FoldedFittedZeroHeight
import Cartan.Lib.SeedChamberGeometry
import Cartan.Lib.FoldedSlabPrescribedForce

noncomputable section

namespace Cartan.FittedPrescribedSourceIdentity

open Function Set Folded FittedTraceCofactorFrame FittedTraceRealCofactors FittedTraceDilationJets
open FittedTraceDilationLaw FittedTraceSphericalFrame FittedTraceSourceCoordinates
open FoldedFittedForceSampling FoldedAngularSpliceAssembly FoldedContactNormalVariation

def sourceValue (data : MovingData) (param beta label : ℝ) :=
  Real.sin beta * Real.sin (3 * label) *
    strippedTrace data param (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2)

theorem sine_product {beta label : ℝ} (inside : interior beta label) :
    √(Real.sin beta ^ 2 * Real.sin (3 * label) ^ 2) = Real.sin beta * Real.sin (3 * label) := by
  have angle : 3 * label ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [inside.2.1], by linarith [inside.2.2]⟩
  rw [← mul_pow, Real.sqrt_sq (mul_pos (sine_data inside.1).1 (sine_data angle).1).le]

private theorem physical_cone_ne {data : MovingData} {param beta label : ℝ} (hp : 0 < param)
    (tube : BufferedTube data param) (inside : interior beta label) :
    coneNormal (dilatedSection param (compactPoint data param)) beta label ≠ 0 := by
  let fitted := roundSection data (fittedRows data param)
  let physical := dilatedSection param fitted
  have eqn : fitted = compactPoint data param := funext₂ (FittedSquareLevels.fitted_compact data param)
  have labels : label ∈ FoldedSquareTube.labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  have rank := FittedSourceTraceFrame.physical_rank hp tube (site := (beta,label)) inside.1 labels
  have diff : DifferentiableAt ℝ (uncurry physical) (beta,label) := by
    by_contra bad
    change Injective (fderiv ℝ (uncurry physical) (beta,label)) at rank
    rw [fderiv_zero_of_not_differentiableAt bad] at rank
    exact one_ne_zero (rank (a₁ := (1 : ℝ × ℝ)) (a₂ := 0) rfl)
  have area := (FoldedSlabPhysicalJets.frame_of_derivative physical (beta,label) diff
    (FoldedPhysicalTraceFrame.physical_unit hp tube (fittedRows data param)) rank).2
  rw [← eqn]
  have scale : coneNormal physical beta label = (Real.sin beta)⁻¹ •
      FoldedMeridianCofactor.areaNormal (physical beta label) (derivAxis 0 physical beta label) (derivAxis 1 physical beta label) := by
    ext slot
    fin_cases slot <;> simp [coneNormal, tangent, axisScale, FoldedMeridianCofactor.area_entries, PiLp.smul_apply] <;> ring
  rw [show dilatedSection param fitted = physical from rfl, scale]
  exact smul_ne_zero (inv_ne_zero (sine_data inside.1).1.ne') area

theorem source_factors {data : MovingData} {param beta label : ℝ} (hp : 0 < param)
    (tube : BufferedTube data param) (inside : interior beta label) :
    let points := compactPoint data param
    let normal := coneNormal points beta label
    0 < weightedNormalSq param normal ∧ ‖normal‖ ≠ 0 ∧
      0 < √(1 - (1 - param) * (compactNormal points beta label 2) ^ 2) := by
  intro points normal
  have hr := (sine_data inside.1).1
  obtain ⟨hl, _, _, frame⟩ := physical_frame hp (points := points) (unit tube) (site := (beta,label))
    (regular tube inside) hr.ne'
  have hn := norm_ne_zero_iff.mpr (physical_cone_ne hp tube inside)
  obtain ⟨weight, nz, factor⟩ := normal_factor (Real.sqrt_pos.mpr hp) hl hn (gauge_normal frame)
  rw [Real.sq_sqrt hp.le] at weight factor
  refine ⟨weight, nz, ?_⟩
  change √(1 - (1 - param) * (direction normal 2) ^ 2) = _ at factor
  rw [normal_direction hr, factor]
  exact div_pos (mul_pos (mul_pos (pow_pos hl _) (Real.sqrt_pos.mpr hp)) (lt_of_le_of_ne (norm_nonneg _) hn.symm))
    (lt_of_le_of_ne (norm_nonneg _) nz.symm)

theorem source_eq_defect {data : MovingData} {param beta label : ℝ} (hp : 0 < param)
    (tube : BufferedTube data param) (inside : interior beta label) :
    sourceValue data param beta label = defect param (compactPoint data param) beta label := by
  have pos := source_factors hp tube inside
  rw [sourceValue, ← sine_product inside]
  exact stripped_eq tube inside pos.1.ne' pos.2.1

theorem physical_density {data : MovingData} {param beta label : ℝ} {dim : ℕ} (hp : 0 < param)
    (dimScale : (dim - 1 : ℕ) * param = 3) (tube : BufferedTube data param) (inside : interior beta label) :
    let points := compactPoint data param
    let physical := dilatedSection param points
    √(1 - physical beta label 2 ^ 2) * (physicalGeometry dim physical beta label).trace =
      (√(1 - points beta label 2 ^ 2) / √(1 - (1 - param) * (compactNormal points beta label 2) ^ 2)) *
        sourceValue data param beta label := by
  intro points physical
  let length := ‖FoldedMeridianUndilation.stretch (√param)⁻¹ (points beta label)‖
  let normal := coneNormal points beta label
  let spherical := coneNormal physical beta label
  let num := traceNumerator dim (physical beta label) spherical (tangent physical beta label) (secondJet physical beta label)
  have hr := (sine_data inside.1).1
  have hs := Real.sqrt_pos.mpr hp
  have hn : ‖spherical‖ ≠ 0 := norm_ne_zero_iff.mpr (physical_cone_ne hp tube inside)
  obtain ⟨hl, sphereUnit, perp, frame⟩ := physical_frame hp (points := points) (unit tube) (site := (beta,label))
    (regular tube inside) hr.ne'
  change 0 < length at hl
  have gauge : normal = length ^ 3 • dualStretch (√param) spherical := gauge_normal frame
  obtain ⟨_, hc, factor⟩ := normal_factor hs hl hn gauge
  have law := gauge_defect (dim := dim) frame hs hl (by rwa [Real.sq_sqrt hp.le]) sphereUnit perp hn
  rw [Real.sq_sqrt hp.le] at law factor
  have source : sourceValue data param beta label = length ^ 2 * √param * num / ‖normal‖ := by
    rw [source_eq_defect hp tube inside, defect]
    exact congrArg (· / ‖normal‖) law
  have radius : √(1 - points beta label 2 ^ 2) = length * √(1 - physical beta label 2 ^ 2) :=
    radius_eq frame hl (unit tube beta label) sphereUnit
  have trace : (physicalGeometry dim physical beta label).trace = num / ‖spherical‖ :=
    physical_trace dim hr sphereUnit perp hn
  rw [trace, radius, normal_direction hr, factor, source]
  field_simp [hn, hc, hl.ne', hs.ne']

theorem frozen_eq {data : MovingData} {dim : ℕ} (large : 8 ≤ dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) (coord : Coords 6)
    (chamber : coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    let param := SharpContinuation.parameter dim
    let fitted := roundSection data (fittedRows data param)
    FoldedSlabPrescribedForce.frozenForce dim fitted (coord 0) (coord 1) (coord 2) =
      conversion data param true coord * sourceValue data param (sourceBeta data param (coord 0) (coord 1)) (coord 1) := by
  intro param fitted
  let beta := sourceBeta data param (coord 0) (coord 1)
  let compact := compactPoint data param
  let physical := dilatedSection param compact
  have dimPos : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have hp : 0 < param := div_pos (by norm_num) (sub_pos.mpr dimPos)
  have dimScale : (dim - 1 : ℕ) * param = 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dim), Nat.cast_one]
    change ((dim : ℝ) - 1) * (3 / ((dim : ℝ) - 1)) = 3
    field_simp [(sub_pos.mpr dimPos).ne']
  have inside : interior beta (coord 1) := ⟨source_interior tube _ _, chamber⟩
  have fittedField : fitted = compact := funext₂ (FittedSquareLevels.fitted_compact data param)
  have selected : sectionBeta fitted (coord 0) (coord 1) = beta := fitted_beta ..
  have centerEq : center param fitted (coord 0) (coord 1) = physical beta (coord 1) := by
    unfold FoldedAngularSpliceAssembly.center
    rw [selected, fittedField]
  have traceEq : graphTrace dim fitted 0 (coord 0) (coord 1) = (physicalGeometry dim physical beta (coord 1)).trace := by
    change (physicalGeometry dim (physicalAngularGraph param fitted 0) (sectionBeta fitted (coord 0) (coord 1)) (coord 1)).trace = _
    rw [selected]
    have agree := SeedChamberGeometry.geometry_eq (fun source angular site =>
      FoldedFittedZeroHeight.graph_on_interior hp tube (beta := source) (label := angular) site) dim inside
    change physicalGeometry dim (physicalAngularGraph param fitted 0) beta (coord 1) =
      physicalGeometry dim (dilatedSection param fitted) beta (coord 1) at agree
    rw [agree, fittedField]
  have density := physical_density hp dimScale tube inside
  change √(1 - physical beta (coord 1) 2 ^ 2) * (physicalGeometry dim physical beta (coord 1)).trace = _ at density
  change ((√(1 - center param fitted (coord 0) (coord 1) 2 ^ 2) * ratio param fitted (coord 0) (coord 1) 0) *
    graphTrace dim fitted 0 (coord 0) (coord 1)) / _ = _
  rw [centerEq, traceEq, show ratio param fitted (coord 0) (coord 1) 0 = 1 by simp [ratio], mul_one, density]
  simp only [ratio, fitted, FoldedFittedCenterHessian.fitted_slice, conversion, ite_true]
  ring

end Cartan.FittedPrescribedSourceIdentity
