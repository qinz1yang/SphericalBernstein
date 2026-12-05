import Cartan.Lib.FoldedFinePrescribedVolume
import Cartan.Lib.CylinderTailWeight

noncomputable section

open Set MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedBufferedEnergyMass

open Folded FoldedCenterPreparation SharpContinuation

theorem slopeSq_nonneg (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (time label : ℝ) :
    0 ≤ slopeSq param sectionMap height time label := by
  unfold slopeSq
  positivity

theorem jac_positive {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (param time : ℝ) {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    0 < (measureSlice (sectionSlice sectionMap) param time label).jac := by
  obtain ⟨_, regular, _, _⟩ := FoldedVolumeAngularFrame.angular_frame buffer time inside (height := 0) (by norm_num)
  have tangent : deriv (sectionSlice sectionMap time) label ≠ 0 := by simpa [parallelSlice] using regular
  have gaps (index : Fin 3) : 0 < sliceGap (sectionSlice sectionMap time label) index := by
    simpa [parallelSlice] using FoldedVolumeAngularFrame.positive_gaps buffer time inside (height := 0) (by norm_num) index
  have cosine : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
  exact div_pos (mul_pos (norm_pos_iff.mpr tangent) (Finset.prod_pos fun index _ => gaps index)) cosine

theorem energySq_nonneg {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {param : ℝ} (nonneg : 0 ≤ param) (height : Field ℝ) : 0 ≤ energySq param sectionMap height := by
  apply integral_nonneg
  intro time
  apply intervalIntegral.integral_nonneg_of_ae_restrict (by positivity)
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi / 6))] with label inside
  have cosine : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg (CylinderTailWeight.weight_pos nonneg time).le (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num) cosine.le)) (jac_positive buffer param time inside).le) (Real.sqrt_nonneg _))
    (add_nonneg (sq_nonneg _) (slopeSq_nonneg ..))

private def sampleLinear {dim : ℕ} (axis : Vec dim) : Vec 4 →L[ℝ] Vec (dim + 6) :=
  LinearMap.toContinuousLinearMap
    { toFun := meridianPoint axis
      map_add' := by
        intro first second
        apply (coordinates dim).injective
        simp only [meridianPoint, LinearIsometryEquiv.apply_symm_apply, map_add]
        congr 1
        ext <;> simp [add_smul] <;> try rfl
        have joined : (!₂[first 0 + second 0, first 1 + second 1, 0, 0, 0] : Vec 5) =
            !₂[first 0, first 1, 0, 0, 0] + !₂[second 0, second 1, 0, 0, 0] := by
          ext index; fin_cases index <;> simp
        rw [joined, map_add]
        rfl
      map_smul' := by
        intro scalar point
        apply (coordinates dim).injective
        simp only [meridianPoint, LinearIsometryEquiv.apply_symm_apply, map_smul]
        congr 1
        ext <;> simp [smul_smul] <;> try rfl
        have scaled : (!₂[scalar * point 0, scalar * point 1, 0, 0, 0] : Vec 5) =
            scalar • !₂[point 0, point 1, 0, 0, 0] := by
          ext index; fin_cases index <;> simp
        rw [scaled, map_smul]
        rfl }

theorem volumeError_height_differentiable {dim : ℕ} {force : Vec (dim + 6) → ℝ}
    (smooth : Differentiable ℝ force) (param : ℝ) (sectionMap : Field (Vec 4)) (axis : Vec dim)
    (time label : ℝ) : Differentiable ℝ (fun height => volumeError param sectionMap force axis
      (BindingCayleyColumns.center time label height)) := by
  let physical := dilatedSection param sectionMap
  let beta := sectionBeta sectionMap time label
  let base := physical beta label
  let radius := √(1 - base 2 ^ 2)
  let point := parallelSlice (sectionSlice sectionMap) time label
  let curv := (measureSlice (sectionSlice sectionMap) param time label).curv
  have angular : Differentiable ℝ point := fun height =>
    (FoldedTubeDualCoordinate.height_derivative (sectionSlice sectionMap) time label height).differentiableAt
  have entry (index : Fin 3) : Differentiable ℝ (fun height => point height index) := by
    exact (differentiable_piLp 2).mp angular index
  change Differentiable ℝ (fun height => radius * ((∏ index : Fin 4, (Real.cos height - curv index * Real.sin height)) *
    force (sampleLinear axis !₂[radius * point height 0, radius * point height 1, base 2, radius * point height 2]) -
      (physicalGeometry dim physical beta label).trace))
  have vector : Differentiable ℝ (fun height => (!₂[radius * point height 0, radius * point height 1,
      base 2, radius * point height 2] : Vec 4)) := by
    apply (differentiable_piLp 2).mpr
    intro index
    fin_cases index <;> first | exact (entry _).const_mul radius | exact differentiable_const _
  have sample := smooth.comp ((sampleLinear axis).differentiable.comp vector)
  apply Differentiable.const_mul
  apply Differentiable.sub _ (differentiable_const _)
  exact (Differentiable.fun_finsetProd fun index _ => by fun_prop).mul sample

theorem volumeError_le_height {moving : MovingData} {dim : ℕ} {tolerance : ℝ} {rows : BandRows}
    {force : Vec (dim + 6) → ℝ} (ready : preparedCenter moving dim tolerance rows force)
    (small : SmallVolumeDerivative dim (roundSection moving rows) force) (axis : Vec dim)
    (unit : ‖axis‖ = 1) (time : ℝ) {label height : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6))
    (gate : |height| ≤ 1 / 2 ^ 23) :
    |volumeError (parameter dim) (roundSection moving rows) force axis (BindingCayleyColumns.center time label height)| ≤
      √(1 + (measureSlice (sectionSlice (roundSection moving rows)) (parameter dim) time label).speed ^ 2) / 65536 * |height| := by
  obtain ⟨_, _, _, _, smooth, _, _, error⟩ := ready
  let bound : ℝ := 1 / 2 ^ 23
  let ratio := √(1 + (measureSlice (sectionSlice (roundSection moving rows)) (parameter dim) time label).speed ^ 2) / 65536
  let density := fun amp => volumeError (parameter dim) (roundSection moving rows) force axis
    (BindingCayleyColumns.center time label amp)
  have zero : density 0 = 0 := (error axis unit time label 0 inside (by norm_num)).1
  have diff : Differentiable ℝ density := volumeError_height_differentiable (smooth.differentiable (by simp))
    (parameter dim) (roundSection moving rows) axis time label
  have estimate (amp : ℝ) (mem : amp ∈ Icc (-bound) bound) : ‖deriv density amp‖ ≤ ratio :=
    small axis unit time label inside amp (abs_le.mpr mem)
  have controlled := (convex_Icc (-bound) bound).norm_image_sub_le_of_norm_deriv_le
    (fun arg _ => diff arg) estimate (x := 0) (y := height) (by constructor <;> norm_num [bound]) (abs_le.mp gate)
  simpa only [zero, sub_zero, Real.norm_eq_abs] using controlled

end Cartan.FoldedBufferedEnergyMass
