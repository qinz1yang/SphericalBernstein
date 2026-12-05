import Cartan.Lib.FoldedSquareInverse
import Cartan.Lib.FoldedSectionNormalization
import Cartan.Lib.FoldedBufferedTube

noncomputable section

open Set

namespace Cartan.FoldedSpliceRadius

open Folded FoldedCenterPreparation FoldedSquareInverse FoldedSectionNormalization

theorem dilated_radius {sectionMap : Field (Vec 4)} {param time beta label : ℝ} (hp : 0 < param)
    (unitPoint : ‖sectionMap beta label‖ = 1)
    (axial : (sectionMap beta label 2) ^ 2 = logSquare time) :
    1 - (dilatedSection param sectionMap beta label 2) ^ 2 = param / (param + Real.exp (2 * time)) := by
  let point := sectionMap beta label
  let dilated : Vec 4 := !₂[point 0, point 1, point 2 / √param, point 3]
  have square := EuclideanSpace.real_norm_sq_eq point
  rw [Fin.sum_univ_four, show ‖point‖ = 1 from unitPoint, one_pow] at square
  have decomp := EuclideanSpace.real_norm_sq_eq dilated
  rw [Fin.sum_univ_four] at decomp
  change ‖dilated‖ ^ 2 = point 0 ^ 2 + point 1 ^ 2 + (point 2 / √param) ^ 2 + point 3 ^ 2 at decomp
  rw [div_pow, Real.sq_sqrt hp.le] at decomp
  have original : 0 < 1 - point 2 ^ 2 := sub_pos.mpr (axial.trans_lt (logSquare_mem time).2)
  have pos : 0 < ‖dilated‖ ^ 2 := by
    linarith [div_nonneg (sq_nonneg (point 2)) hp.le]
  change 1 - (‖dilated‖⁻¹ * (point 2 / √param)) ^ 2 = _
  rw [mul_pow, inv_pow, div_pow, Real.sq_sqrt hp.le]
  have expPos := Real.exp_pos (2 * time)
  have size : ‖dilated‖ ^ 2 = 1 - point 2 ^ 2 + point 2 ^ 2 / param := by linarith
  change point 2 ^ 2 = Real.exp (2 * time) / (1 + Real.exp (2 * time)) at axial
  generalize Real.exp (2 * time) = odds at expPos axial ⊢
  have scaled : ‖dilated‖ ^ 2 * (param * (1 + odds)) = param + odds := by
    rw [size, axial]
    field_simp [hp.ne', (show 0 < 1 + odds by linarith).ne']
    ring
  apply (eq_div_iff (add_pos hp expPos).ne').mpr
  rw [sub_mul, one_mul]
  conv_lhs => rhs; rw [← scaled]
  have cancel : (‖dilated‖ ^ 2)⁻¹ * (point 2 ^ 2 / param) * (‖dilated‖ ^ 2 * (param * (1 + odds))) = odds := by
    calc
      _ = ((‖dilated‖ ^ 2)⁻¹ * ‖dilated‖ ^ 2) * (param⁻¹ * param) * (point 2 ^ 2 * (1 + odds)) := by ring
      _ = odds := by rw [inv_mul_cancel₀ pos.ne', inv_mul_cancel₀ hp.ne', one_mul, one_mul]
                     exact (eq_div_iff (show 0 < 1 + odds by linarith).ne').mp axial
  rw [cancel]
  ring

theorem center_radius (data : MovingData) {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (buffer : SectionBuffer (roundSection data rows)) (time : ℝ) {label : ℝ}
    (inLabel : label ∈ Icc (0 : ℝ) (Real.pi / 6)) :
    let sectionMap := roundSection data rows
    let center := dilatedSection param sectionMap (sectionBeta sectionMap time label) label
    1 - center 2 ^ 2 = param / (param + Real.exp (2 * time)) := by
  have symmetric : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) :=
    ⟨le_trans (by linarith [Real.pi_pos]) inLabel.1, inLabel.2⟩
  obtain ⟨_, _, axial⟩ := sectionBeta_facts buffer time symmetric
  let beta := sectionBeta (roundSection data rows) time label
  have radial : Real.sin beta ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by
    nlinarith [Real.sin_sq_add_cos_sq beta, sq_nonneg (Real.cos beta)]⟩
  exact dilated_radius hp (roundSection_unit data rows beta label (tube.radial label inLabel _ radial).1) axial

end Cartan.FoldedSpliceRadius
