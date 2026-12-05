import Cartan.Lib.UnitCellCoefficientRegularity
import Cartan.Lib.CylinderFluxInterpolation

noncomputable section

open Set

namespace Cartan.AdjustedCellCoefficients

open UnitCellCoefficientRegularity CylinderCellPullback CylinderFluxInterpolation

private theorem weightValue (cell : Cell .cylinder) (time angle : ℝ) :
    cell.weight time angle = (if cell.col.val + 1 = 56 then 1 - angle else 1) := one_mul _

theorem regularBare {ref : ℝ} (nonneg : 0 ≤ ref) (upper : ℝ) (cell : Cell .cylinder) :
    Regular (fun point => bare ref upper cell.row point.1) :=
  Regular.of_continuous (((CylinderTailWeight.mass_continuous nonneg).comp
    (site_continuous upper cell).fst).mul continuous_const)

theorem regularRhoQuotient (cell : Cell .cylinder) :
    Regular (fun point => rho cell.col point.2 / cell.weight point.1 point.2) := by
  by_cases focal : cell.col.val + 1 = 56
  · let scale := 3 * stepZ
    have posScale : 0 < scale := mul_pos (by norm_num) stepZ_pos
    have extension : Continuous (fun point : ℝ × ℝ => scale * Real.sinc (scale * (1 - point.2))) :=
      continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul (continuous_const.sub continuous_snd)))
    apply (Regular.of_continuous extension).congr
    intro point inside
    have gap := sub_pos.mpr inside.2.2
    have lastCol : cell.col.val = 55 := by omega
    have argument : 3 * gridZ cell.col point.2 = Real.pi / 2 - scale * (1 - point.2) := by
      simp only [gridZ, lastCol, Nat.cast_ofNat, scale, stepZ, CylinderWindowFlux.angularWidth]
      ring
    simp only [rho, argument, Real.cos_pi_div_two_sub, weightValue, focal, if_true,
      Real.sinc_of_ne_zero (mul_pos posScale gap).ne']
    field_simp [posScale.ne', gap.ne'] <;> ring
  · simp only [weightValue, focal, if_false, div_one]
    apply Regular.of_continuous
    unfold rho gridZ
    fun_prop

private theorem regularAngularQuotients (cell : Cell .cylinder) (bottom top : ℝ) :
    Regular (fun point => zMix cell.col bottom top point.2 / cell.weight point.1 point.2) ∧
      Regular (fun point => zSlope cell.col bottom top point.2 / cell.weight point.1 point.2) := by
  by_cases focal : cell.col.val + 1 = 56
  · simp only [zMix, zSlope, weightValue, focal, if_true]
    constructor
    · apply (Regular.of_continuous (entry := fun point : ℝ × ℝ => (1 - point.2) * bottom) (by fun_prop)).congr
      intro point inside
      have gap := (sub_pos.mpr inside.2.2).ne'
      field_simp [gap] <;> ring
    · apply (Regular.of_continuous (continuous_const (y := -2 * bottom))).congr
      intro point inside
      have gap := (sub_pos.mpr inside.2.2).ne'
      field_simp [gap] <;> ring
  · simp only [zMix, zSlope, weightValue, focal, if_false, div_one]
    constructor <;> apply Regular.of_continuous <;> fun_prop

theorem regularFlux (param ref upper : ℝ) (nonneg : 0 ≤ ref) (flux : Flux) (cell : Cell .cylinder) :
    (∀ axis : Fin 2, Regular (fun point =>
      (![vx param ref upper flux cell point.1 point.2 / cell.weight point.1 point.2,
         vz ref upper flux cell point.1 point.2 / cell.weight point.1 point.2] : Coords 2) axis)) ∧
    Regular (fun point => (vxt param ref upper flux cell point.1 point.2 + vzy ref upper flux cell point.1 point.2) /
      cell.weight point.1 point.2) := by
  let left := xFace param ref upper flux cell.col cell.row.castSucc
  let right := xFace param ref upper flux cell.col cell.row.succ
  have interpolate : Regular (fun point : ℝ × ℝ => left + point.1 * (right - left)) :=
    Regular.of_continuous (by fun_prop)
  have radial := regularRhoQuotient cell
  obtain ⟨angular, slope⟩ := regularAngularQuotients cell
    (zFace flux cell.row cell.col.castSucc) (zFace flux cell.row cell.col.succ)
  have regBare := regularBare nonneg upper cell
  constructor
  · intro axis
    fin_cases axis
    · change Regular (fun point => vx param ref upper flux cell point.1 point.2 / cell.weight point.1 point.2)
      simpa only [vx, div_mul_eq_mul_div₀] using radial.mul interpolate
    · change Regular (fun point => vz ref upper flux cell point.1 point.2 / cell.weight point.1 point.2)
      simpa only [vz, mul_div_assoc] using regBare.mul angular
  · have radialSlope := radial.mul (Regular.of_continuous (continuous_const (y := right - left)))
    simpa only [vxt, vzy, add_div, div_mul_eq_mul_div₀, mul_div_assoc] using radialSlope.add (regBare.mul slope)

end Cartan.AdjustedCellCoefficients
