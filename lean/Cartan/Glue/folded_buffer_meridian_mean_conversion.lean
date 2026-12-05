import Cartan.Spec.folded_buffer_meridian_mean_conversion
import Cartan.Spec.folded_contact_weight_clock_drift
import Cartan.Spec.folded_presented_contact_first_variation
import Cartan.Spec.folded_presented_contact_coarea
import Cartan.Spec.folded_contact_euler_normal_speed
import Cartan.Spec.folded_parallel_signed_speed_density
import Cartan.Lib.FoldedBufferedVolumeRatio
import Cartan.Lib.FoldedSlabPrescribedForce

namespace Cartan.Glue

open AngularCylinder Folded FoldedContactNormalVariation FoldedCoreSlab

attribute [local irreducible] Folded.roundSection Folded.sectionSlice FoldedCoreSlab.ray
  FoldedContactNormalVariation.parallelWeight FoldedContactNormalVariation.graphTrace
  FoldedContactNormalVariation.signedSpeedDensity FoldedAngularSpliceAssembly.ratio
  AngularCylinder.weightedMean contactDensity contactTrace

set_option maxHeartbeats 1600000 in
theorem folded_buffer_meridian_mean_conversion :
    Cartan.Spec.folded_contact_weight_clock_drift →
    Cartan.Spec.folded_presented_contact_first_variation →
    Cartan.Spec.folded_presented_contact_coarea →
    Cartan.Spec.folded_contact_euler_normal_speed →
    Cartan.Spec.folded_parallel_signed_speed_density →
    Cartan.Spec.folded_buffer_meridian_mean_conversion := by
  intro clock variation coarea physical signedSpeed moving dim dimension param tube rows caps sectionMap
    buffer height smooth graph presented logq radial label inside small point
  let points := sectionSlice sectionMap
  let angle := height logq label
  let jacobian := FoldedAngularSpliceAssembly.ratio param sectionMap logq label angle
  let density := contactDensity points param logq label angle (derivAxis 0 height logq label)
    (derivAxis 1 height logq label)
  let reference := FoldedContactEulerTesting.reference points param (logq, label)
  let factor := density / (reference * length (grad graph.defining point))
  let mean := weightedMean (radialDrift param) graph.defining point
  let radius := parallelWeight param sectionMap logq label 0
  let physicalTrace := graphTrace dim sectionMap height logq label
  have positive : 0 < param := by
    change 0 < 3 / ((dim : ℝ) - 1)
    exact div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  have regular (time arg : ℝ) (valid : arg ∈ Set.Ioo (0 : ℝ) (Real.pi / 6)) :
      ContDiffAt ℝ 3 (Function.uncurry points) (time, arg) ∧ ‖points time arg‖ = 1 :=
    ⟨(FoldedInteriorAngularChart.slice_smooth moving tube rows caps buffer time arg valid).of_le (by simp),
      FoldedInteriorAngularChart.slice_unit moving tube rows buffer time arg valid⟩
  have radialOpen : Real.exp logq ∈ Set.Ioo (1 / 4 : ℝ) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
  have offsetOpen : |height logq label| < 1 / 2 ^ 22 := small.trans_lt (by norm_num)
  have euler : contactTrace points param height logq label = factor * mean :=
    variation param positive (radialDrift param) (clock param positive) sectionMap buffer regular
      height smooth graph presented logq radialOpen label inside offsetOpen
  have factorEq : factor = jacobian := coarea param positive sectionMap buffer regular height smooth
    graph presented logq radialOpen label inside offsetOpen
  have jacobianPos : 0 < jacobian := FoldedBufferedVolumeRatio.ratio_positive moving tube rows caps
    buffer logq label angle inside (small.trans (by norm_num))
  obtain ⟨orientation, unit, speed⟩ := signedSpeed moving dim dimension tube rows caps buffer logq label inside
  have weightEq : parallelWeight param sectionMap logq label angle = radius * jacobian :=
    FoldedSlabPrescribedForce.weight_eq_center_mul_ratio param sectionMap logq label angle
  have balance : jacobian * mean = jacobian * (orientation * (radius * physicalTrace)) := calc
    jacobian * mean = contactTrace points param height logq label := by rw [euler, factorEq]
    _ = signedSpeedDensity param sectionMap height logq label * physicalTrace :=
      physical moving dim dimension tube rows caps buffer height smooth logq label inside small
    _ = (orientation * (radius * jacobian)) * physicalTrace := by rw [speed height smooth small, weightEq]
    _ = jacobian * (orientation * (radius * physicalTrace)) := by ring
  change |mean| = |radius * physicalTrace|
  rw [mul_left_cancel₀ jacobianPos.ne' balance, abs_mul orientation, unit, one_mul]

end Cartan.Glue
