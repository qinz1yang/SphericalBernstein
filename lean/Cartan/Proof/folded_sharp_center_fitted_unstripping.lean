import Cartan.Spec.folded_sharp_center_fitted_unstripping
import Cartan.Lib.FittedPrescribedSourceIdentity

namespace Cartan.Proof

open Folded FoldedFittedForceSampling FittedPrescribedSourceIdentity

theorem folded_sharp_center_fitted_unstripping : Cartan.Spec.folded_sharp_center_fitted_unstripping := by
  intro moving dim large param tube fitted logq label chamber
  let beta := sourceBeta moving param logq label
  have inside : interior beta label := ⟨source_interior tube logq label, chamber⟩
  have dimPos : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr dimPos)
  have dimScale : (dim - 1 : ℕ) * param = 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dim), Nat.cast_one]
    change ((dim : ℝ) - 1) * (3 / ((dim : ℝ) - 1)) = 3
    field_simp [(sub_pos.mpr dimPos).ne']
  have fittedEq : fitted = compactPoint moving param :=
    funext₂ (FittedSquareLevels.fitted_compact moving param)
  let physical := dilatedSection param (compactPoint moving param)
  let speed := Real.sqrt (1 + (measureSlice (angularSlice moving param) param logq label).speed ^ 2)
  have density := physical_density positive dimScale tube inside
  change √(1 - physical beta label 2 ^ 2) * (physicalGeometry dim physical beta label).trace = _ at density
  unfold FoldedSlabTraceCoordinates.weightedCenter FoldedSharpCenterForceCoordinates.convertedValue
  rw [fitted_beta, FoldedFittedCenterHessian.fitted_slice, fittedEq]
  change speed * √(1 - physical beta label 2 ^ 2) * (physicalGeometry dim physical beta label).trace =
    (speed * _) * (√(Real.sin beta ^ 2 * Real.sin (3 * label) ^ 2) * _)
  rw [mul_assoc speed, density, sine_product inside]
  exact (mul_assoc speed _ _).symm

end Cartan.Proof
