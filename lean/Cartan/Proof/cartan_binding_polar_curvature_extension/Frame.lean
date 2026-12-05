import Cartan.Proof.cartan_binding_polar_curvature_extension.Calculus

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof.BindingPolarCurvature

open Folded FoldedBindingCollar

variable {param : ℝ} {sectionMap : Field (Vec 4)} (frame : PolarFrame param sectionMap)

theorem first_gaps_positive {label : ℝ} (hz : label ∈ Icc 0 wall) :
    0 < sliceGap (frame.point (0, label)) 0 ∧ 0 < sliceGap (frame.point (0, label)) 1 := by
  rw [(frame.limit_frame label hz).1]
  change 0 < Real.cos label ∧ 0 < Real.cos label + √3 * Real.sin label
  have hc := Real.cos_pos_of_mem_Ioo (show label ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [hz.1, Real.pi_pos], by linarith [hz.2, show wall = Real.pi / 6 from rfl, Real.pi_pos]⟩)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hz.1 (by linarith [hz.2, show wall = Real.pi / 6 from rfl, Real.pi_pos])
  exact ⟨hc, add_pos_of_pos_of_nonneg hc (mul_nonneg (Real.sqrt_nonneg _) hs)⟩

theorem tangent_nonzero {label : ℝ} (hz : label ∈ Icc 0 wall) :
    labelJet frame.point (0, label) ≠ 0 := by
  let coord := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1
  have agree (angle : ℝ) (ha : angle ∈ Icc 0 wall) : coord (frame.point (0, angle)) = Real.sin angle := by
    rw [(frame.limit_frame angle ha).1]
    rfl
  have pointDiff := hasDeriv_labelJet ((frame.point_smooth 0 ⟨le_rfl, frame.positive.le⟩ label hz).differentiableAt (by simp))
  have projected : HasDerivAt (fun angle => coord (frame.point (0, angle)))
      (coord (labelJet frame.point (0, label))) label := coord.hasFDerivAt.comp_hasDerivAt label pointDiff
  have unique := uniqueDiffOn_Icc wall_pos label hz
  have derivValue := (projected.hasDerivWithinAt.derivWithin unique).symm.trans
    (((Real.hasDerivAt_sin label).hasDerivWithinAt.congr_of_mem agree hz).derivWithin unique)
  have hc := (first_gaps_positive frame hz).1
  rw [(frame.limit_frame label hz).1] at hc
  change 0 < Real.cos label at hc
  intro heq
  rw [heq, map_zero] at derivValue
  exact hc.ne' derivValue.symm

theorem sample_jets {logq label : ℝ} (hz : label ∈ Ioo 0 wall)
    (hr : radiusAt param logq < frame.width) :
    let points := sectionSlice sectionMap
    let pair := (radiusAt param logq, label)
    derivAxis 1 points logq label = labelJet frame.point pair ∧
      derivAxis 1 (derivAxis 1 points) logq label = labelJet (labelJet frame.point) pair := by
  let radial := radiusAt param logq
  let points := sectionSlice sectionMap
  have inside : radial ∈ Icc 0 frame.width := ⟨Real.sqrt_nonneg _, hr.le⟩
  have values : EqOn (points logq) (fun angle => frame.point (radial, angle)) (Ioo 0 wall) :=
    fun angle ha => (frame.samples logq angle ha hr).1
  have first : EqOn (derivAxis 1 points logq) (fun angle => labelJet frame.point (radial, angle))
      (Ioo 0 wall) := by
    intro angle ha
    change deriv (points logq) angle = _
    exact (values.deriv isOpen_Ioo ha).trans (hasDeriv_labelJet ((frame.point_smooth radial inside
      angle ⟨ha.1.le, ha.2.le⟩).differentiableAt (by simp))).deriv
  refine ⟨first hz, ?_⟩
  change deriv (derivAxis 1 points logq) label = _
  exact (first.deriv isOpen_Ioo hz).trans (hasDeriv_labelJet ((labelJet_smooth frame.point_smooth
    radial inside label ⟨hz.1.le, hz.2.le⟩).differentiableAt (by simp))).deriv

end Cartan.Proof.BindingPolarCurvature
