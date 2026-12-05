import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedBufferSampleRecovery

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.FoldedEndpointRadialWeights

open Folded FoldedSlice FoldedCenterPreparation FoldedBufferRadialRecovery FoldedMeridianSampling

def logRadius (entry : ℝ) := Real.log (entry / √(1-entry^2))

def weight (param entry : ℝ) := √(param + (1-param)*entry^2)

def axial (param entry : ℝ) := entry / weight param entry

def radius (param entry : ℝ) := √(1 - axial param entry ^ 2)

theorem source_entry {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) {beta label : ℝ}
    (hb : beta ∈ Ioo (0 : ℝ) (Real.pi/2)) (hl : label ∈ SharpContinuation.labels) :
    sectionMap beta label 2 ∈ Ioo (0 : ℝ) 1 := by
  have mem := Ioo_subset_Icc_self hb
  have rad := radius_mem beta
  have lo := axial_nonneg buffer mem hl
  have nz := fun zero => hb.2.ne (FoldedBufferSampleRecovery.beta_end_of_axial_zero buffer mem hl zero)
  have positive : 0 < sectionMap beta label 2 := lt_of_le_of_ne lo (Ne.symm nz)
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,Real.pi_pos])
  have lower := square_strictAnti buffer hl (left_mem_Icc.mpr zero_le_one) rad (sq_pos_of_pos hs)
  rw [squareAt, beta_of_radius mem] at lower
  have top : squareAt sectionMap label 0 = 1 := by simp [squareAt, (axial_ends buffer hl).1]
  rw [top] at lower
  exact ⟨positive, by nlinarith⟩

theorem entries {param entry : ℝ} (positive : 0 < param) (inside : entry ∈ Ioo (0 : ℝ) 1) :
    0 < 1-entry^2 ∧ 0 < weight param entry ∧ axial param entry ∈ Ioo (0 : ℝ) 1 ∧ 0 < radius param entry := by
  have rad : 0 < 1-entry^2 := by nlinarith [mul_pos (sub_pos.mpr inside.2) (show 0 < 1+entry by linarith [inside.1])]
  have den : entry^2 < param + (1-param)*entry^2 := by nlinarith [mul_pos positive rad]
  have wp : 0 < weight param entry := Real.sqrt_pos.mpr ((sq_nonneg entry).trans_lt den)
  have ws : weight param entry ^ 2 = param + (1-param)*entry^2 := Real.sq_sqrt ((sq_nonneg entry).trans den.le)
  have bound : axial param entry < 1 := (div_lt_one wp).mpr (by nlinarith [inside.1])
  have lo : 0 < axial param entry := div_pos inside.1 wp
  exact ⟨rad, wp, ⟨lo,bound⟩, Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr bound) (show 0 < 1+axial param entry by linarith)])⟩

theorem smooth_weights {param entry : ℝ} (positive : 0 < param) (inside : entry ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ logRadius entry ∧ ContDiffAt ℝ ∞ (axial param) entry ∧ ContDiffAt ℝ ∞ (radius param) entry := by
  obtain ⟨rad,wp,ab,rp⟩ := entries positive inside
  have logNe := (div_pos inside.1 (Real.sqrt_pos.mpr rad)).ne'
  have ws : ContDiffAt ℝ ∞ (weight param) entry := by
    have den : 0 < param + (1-param)*entry^2 := Real.sqrt_pos.mp wp
    unfold weight; fun_prop (disch := exact den.ne')
  have asmooth : ContDiffAt ℝ ∞ (axial param) entry := contDiffAt_id.div ws wp.ne'
  refine ⟨?_,asmooth,(contDiffAt_const.sub (asmooth.pow 2)).sqrt (Real.sqrt_pos.mp rp).ne'⟩
  exact (contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt rad.ne') (Real.sqrt_pos.mpr rad).ne').log logNe

theorem dilated_axial {sectionMap : Field (Vec 4)} {param beta label : ℝ} (positive : 0 < param)
    (unit : ‖sectionMap beta label‖ = 1) (inside : sectionMap beta label 2 ∈ Ioo (0 : ℝ) 1) :
    dilatedSection param sectionMap beta label 2 = axial param (sectionMap beta label 2) := by
  let point := sectionMap beta label
  let entry := point 2
  let length := ‖scaled param point‖
  have split : 1 ^ 2 = ‖nonaxial point‖ ^ 2 + entry ^ 2 := by
    rw [← unit]; exact meridian_norm_split point
  have scaledEq : length ^ 2 = ‖nonaxial point‖ ^ 2 + entry ^ 2 / param := scaled_norm_split positive point
  have hp := Real.sq_sqrt positive.le
  obtain ⟨_,wp,_,_⟩ := entries positive inside
  have wSq : weight param entry ^ 2 = param + (1-param)*entry^2 := Real.sq_sqrt (Real.sqrt_pos.mp wp).le
  have factor : √param * length = weight param entry := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) wp.le).mp
    rw [mul_pow, hp, scaledEq, wSq]
    field_simp; nlinarith
  change length⁻¹ * (entry / √param) = entry / weight param entry
  rw [← factor]; ring

theorem graph_coordinates {param : ℝ} (sectionMap : Field (Vec 4)) (height : Field ℝ) (beta label : ℝ)
    (positive : 0 < param) (unit : ‖sectionMap beta label‖ = 1) (inside : sectionMap beta label 2 ∈ Ioo (0 : ℝ) 1) :
    let entry := sectionMap beta label 2
    let time := logRadius entry
    let ray := parallelSlice (sectionSlice sectionMap) time label (height time label)
    physicalAngularGraph param sectionMap height beta label =
      !₂[radius param entry * ray 0, radius param entry * ray 1, axial param entry, radius param entry * ray 2] := by
  simp only [physicalAngularGraph, dilated_axial positive unit inside, logRadius, radius]

theorem weighted_unit (weight position : ℝ) (point : Vec 3) (unit : ‖point‖ = 1)
    (partition : weight ^ 2 + position ^ 2 = 1) :
    ‖(!₂[weight * point 0, weight * point 1, position, weight * point 2] : Vec 4)‖ = 1 := by
  have hs : point 0 ^ 2 + point 1 ^ 2 + point 2 ^ 2 = 1 := by
    have eqn := EuclideanSpace.real_norm_sq_eq point
    simpa [unit,Fin.sum_univ_three] using eqn.symm
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm4_sq]
  simp only [Matrix.cons_val, one_pow]
  linear_combination weight^2 * hs + partition

end Cartan.FoldedEndpointRadialWeights
