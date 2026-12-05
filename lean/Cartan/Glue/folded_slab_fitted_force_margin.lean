import Cartan.Spec.folded_slab_fitted_force_margin
import Cartan.Spec.folded_force_fitted_regular_source
import Cartan.Spec.folded_force_inverse_gram_cofactors
import Cartan.Spec.folded_force_unit_ray_unstripping
import Cartan.Spec.folded_force_dilated_normal
import Cartan.Spec.folded_force_dilated_meridian_block
import Cartan.Spec.folded_force_dilated_orbit_block
import Cartan.Lib.FoldedFittedCenterHessian

namespace Cartan.Glue

theorem folded_slab_fitted_force_margin :
    Cartan.Spec.folded_force_fitted_regular_source → Cartan.Spec.folded_force_inverse_gram_cofactors →
    Cartan.Spec.folded_force_unit_ray_unstripping → Cartan.Spec.folded_force_dilated_normal →
    Cartan.Spec.folded_force_dilated_meridian_block → Cartan.Spec.folded_force_dilated_orbit_block →
    Cartan.Spec.folded_slab_fitted_force_margin := by
  intro source minors unstrip transport meridianBlock orbitBlock moving dim dimension param compact tube cylinder
  have positive : 0 < param := by
    change 0 < 3 / ((dim : ℝ) - 1)
    have lower : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith)
  obtain ⟨scalar, gradient, _, _, margin, _, certificate⟩ := compact.2
  refine ⟨2 * scalar, margin, ?_⟩
  intro logq _ label inside
  let beta := sourceBeta moving param logq label
  let points := compactPoint moving param
  let physical := Folded.dilatedSection param points
  let length := SlabForceCone.rayLength param (points beta label)
  let scale := SlabForceCone.normalLength param (compactNormal points beta label)
  let radial := Real.sin beta ^ 2
  let angular := Real.sin (3 * label) ^ 2
  let signed := Real.sqrt (radial * angular) * strippedTrace moving param radial angular
  obtain ⟨latitude, interiorAt, square, smooth, unit, regular, axial, gaps⟩ :=
    source moving param tube logq label inside
  have restored : signed = SlabForceCone.meridian param points beta label + SlabForceCone.orbit points beta label :=
    unstrip minors moving param beta label positive interiorAt smooth regular axial gaps
  obtain ⟨normalEq, radiusEq⟩ := transport param positive points beta label
    (smooth.differentiableAt (by norm_num)) unit regular
  have meridianEq := meridianBlock param positive points beta label smooth unit regular normalEq
  have traceEq : (physicalGeometry dim physical beta label).trace = (length / scale) * signed := calc
    _ = FoldedPhysicalTraceFrame.meridianTrace physical (beta, label) +
          (length / scale) * SlabForceCone.orbit points beta label :=
      orbitBlock dim dimension points beta label unit axial gaps normalEq
    _ = (length / scale) * (SlabForceCone.meridian param points beta label + SlabForceCone.orbit points beta label) := by
      rw [mul_add, meridianEq]
    _ = _ := congrArg ((length / scale) * ·) restored.symm
  let fitted := Folded.roundSection moving (Folded.fittedRows moving param)
  have fittedEq : fitted = points := funext fun lat => funext fun angle => FittedSquareLevels.fitted_compact moving param lat angle
  let speed := Real.sqrt (1 + (measureSlice (angularSlice moving param) param logq label).speed ^ 2)
  have weightedEq : FoldedSlabTraceCoordinates.weightedCenter dim param fitted logq label =
      conversion moving param false ![logq, label, 0, 0, 0, 0] * signed := by
    unfold FoldedSlabTraceCoordinates.weightedCenter
    rw [latitude, FoldedFittedCenterHessian.fitted_slice, fittedEq]
    change speed * Real.sqrt (1 - (physical beta label 2) ^ 2) * (physicalGeometry dim physical beta label).trace =
      speed * (Real.sqrt (1 - (points beta label 2) ^ 2) / scale) * signed
    rw [traceEq, ← radiusEq]
    ring
  rw [weightedEq]
  exact ((cylinder.conversion logq label 0 inside (by norm_num) false signed 0 0).1).trans
    (mul_le_mul_of_nonneg_left (certificate radial angular square).1 (by norm_num))

end Cartan.Glue
