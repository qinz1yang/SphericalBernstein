import Cartan.Spec.folded_slab_weighted_center_stability
import Cartan.Spec.folded_source_trace_density_row_stability
import Cartan.Spec.folded_fitted_source_density_extension
import Cartan.Spec.folded_slab_inverse_source_window
import Cartan.Lib.FoldedHessianPreparedCoefficients

namespace Cartan.Glue

open Set Folded SharpContinuation FoldedBindingSourceLoad

private theorem slab_speed_factor_sub (actual fitted : ℝ) :
    |Real.sqrt (1 + actual ^ 2) - Real.sqrt (1 + fitted ^ 2)| ≤ |actual - fitted| := by
  let vector (speed : ℝ) : ℂ := ⟨1, speed⟩
  have length (speed : ℝ) : ‖vector speed‖ = Real.sqrt (1 + speed ^ 2) := by
    change Real.sqrt (1 * 1 + speed * speed) = _
    rw [one_mul, pow_two]
  calc
    _ = |‖vector actual‖ - ‖vector fitted‖| := by rw [length, length]
    _ ≤ ‖vector actual - vector fitted‖ := abs_norm_sub_norm_le _ _
    _ = _ := by
      change Real.sqrt ((1 - 1) * (1 - 1) + (actual - fitted) * (actual - fitted)) = _
      rw [sub_self, zero_mul, zero_add, ← sq, Real.sqrt_sq_eq_abs]

private theorem slab_density_product {actual fitted speed reference bound error : ℝ}
    (densityError : |actual - fitted| ≤ error + error) (fittedBound : |fitted| ≤ bound)
    (speedBound : |speed| ≤ 2) (speedError : |speed - reference| ≤ error) :
    |speed * actual - reference * fitted| ≤ error * (4 + bound) := by
  calc
    _ = |speed * (actual - fitted) + (speed - reference) * fitted| := by congr 1; ring
    _ ≤ |speed| * |actual - fitted| + |speed - reference| * |fitted| := by
      simpa only [abs_mul] using abs_add_le (speed * (actual - fitted)) ((speed - reference) * fitted)
    _ ≤ 2 * (error + error) + error * bound := add_le_add
      (mul_le_mul speedBound densityError (abs_nonneg _) (by norm_num))
      (mul_le_mul speedError fittedBound (abs_nonneg _) ((abs_nonneg _).trans speedError))
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem folded_slab_weighted_center_stability :
    Cartan.Spec.folded_source_trace_density_row_stability →
    Cartan.Spec.folded_fitted_source_density_extension →
    Cartan.Spec.folded_slab_inverse_source_window →
    Cartan.Spec.folded_slab_weighted_center_stability := by
  intro atSource extend inverseWindow moving dim dimension param tube cylinder tolerance positive
  let fitted := roundSection moving (fittedRows moving param)
  obtain ⟨value, regular, agrees⟩ := extend moving dim dimension tube
  obtain ⟨window, compact, interiorWindow, roots⟩ := inverseWindow moving dim dimension tube
  let chamber := Icc (0 : ℝ) (Real.pi / 6)
  have compactSites : IsCompact (window ×ˢ chamber) := compact.prod isCompact_Icc
  have regularSites : ContinuousOn value (window ×ˢ chamber) :=
    regular.mono fun _ member => ⟨interiorWindow member.1, member.2⟩
  obtain ⟨rawBound, boundAt⟩ := compactSites.exists_bound_of_continuousOn regularSites
  let bound := max rawBound 0
  have denom : 0 < 4 + bound := by linarith only [show 0 ≤ bound from le_max_right ..]
  let error := tolerance / (4 + bound)
  have errorPos : 0 < error := div_pos positive denom
  obtain ⟨delta, deltaPos, resample⟩ := Metric.uniformContinuousOn_iff.mp
    (compactSites.uniformContinuousOn_of_continuous regularSites) error errorPos
  have fixedFine := atSource moving dim dimension tube error errorPos
  have rootFine := roots (delta / 2) (half_pos deltaPos)
  have speedFine := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension
    tube cylinder error errorPos
  obtain ⟨cutoff, cutoffPos, estimates⟩ := (fixedFine.and rootFine).and speedFine
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready logq radial label labelReg
  obtain ⟨⟨fixedAt, rootAt⟩, _, _, coeffAt, budgetAt⟩ := estimates rows force ready
  let actual := roundSection moving rows
  let actualBeta := sectionBeta actual logq label
  let fittedBeta := sectionBeta fitted logq label
  have labelClosed : label ∈ chamber := ⟨labelReg.1.le, labelReg.2.le⟩
  obtain ⟨actualIn, fittedIn, nearRoots⟩ := rootAt logq radial label labelClosed
  have actualSite : (actualBeta, label) ∈ window ×ˢ chamber := ⟨actualIn, labelClosed⟩
  have fittedSite : (fittedBeta, label) ∈ window ×ˢ chamber := ⟨fittedIn, labelClosed⟩
  have actualInterior : interior actualBeta label := ⟨interiorWindow actualIn, labelReg⟩
  have fittedInterior : interior fittedBeta label := ⟨interiorWindow fittedIn, labelReg⟩
  have nearSites : dist (actualBeta, label) (fittedBeta, label) < delta := by
    rw [dist_prod_same_right, Real.dist_eq]
    exact nearRoots.trans_lt (half_lt_self deltaPos)
  have transport : |density dim fitted actualBeta label - density dim fitted fittedBeta label| ≤ error := by
    rw [← agrees _ _ actualInterior, ← agrees _ _ fittedInterior]
    simpa only [Real.dist_eq] using (resample _ actualSite _ fittedSite nearSites).le
  have size : |density dim fitted fittedBeta label| ≤ bound := by
    rw [← agrees _ _ fittedInterior]
    exact (show |value (fittedBeta, label)| ≤ rawBound by
      simpa only [Real.norm_eq_abs] using boundAt _ fittedSite).trans (le_max_left ..)
  have densityError : |density dim actual actualBeta label - density dim fitted fittedBeta label| ≤ error + error := by
    calc
      _ ≤ |density dim actual actualBeta label - density dim fitted actualBeta label| +
          |density dim fitted actualBeta label - density dim fitted fittedBeta label| := by
        simpa only [Real.dist_eq] using dist_triangle (density dim actual actualBeta label)
          (density dim fitted actualBeta label) (density dim fitted fittedBeta label)
      _ ≤ _ := add_le_add (fixedAt _ _ actualInterior) transport
  let speed (sectionMap : Field (Vec 4)) := (measureSlice (sectionSlice sectionMap) param logq label).speed
  have speedError : |speed actual - speed fitted| ≤ error := by
    simpa only [speed, fitted, FoldedFittedCenterHessian.fitted_slice] using
      (coeffAt logq label labelReg).2.1
  have speedBound : |Real.sqrt (1 + speed actual ^ 2)| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have within : Real.sqrt (1 + speed actual ^ 2) ≤ 1301 / 1000 := (budgetAt logq label labelReg).2.1
    exact within.trans (by norm_num)
  have factor (sectionMap : Field (Vec 4)) :
      FoldedSlabTraceCoordinates.weightedCenter dim param sectionMap logq label =
        Real.sqrt (1 + speed sectionMap ^ 2) * density dim sectionMap (sectionBeta sectionMap logq label) label :=
    mul_assoc _ _ _
  change |FoldedSlabTraceCoordinates.weightedCenter dim param actual logq label -
    FoldedSlabTraceCoordinates.weightedCenter dim param fitted logq label| ≤ tolerance
  rw [factor, factor]
  calc
    _ ≤ error * (4 + bound) := slab_density_product densityError size speedBound
      ((slab_speed_factor_sub _ _).trans speedError)
    _ = tolerance := div_mul_cancel₀ _ denom.ne'

end Cartan.Glue
