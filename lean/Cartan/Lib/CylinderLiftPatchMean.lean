import Cartan.Lib.CylinderLiftTestDirections
import Cartan.Lib.RoundCodimensionTwoFrame

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.Cylinder

open Cartan.Round

private theorem combine_traces {scale height : ℝ} (ha : scale ≠ 0) (ht : height ≠ 0)
    (hw : scale ^ 2 + height ^ 2 = 1) (dim component curvature : ℝ) :
    scale * (scale⁻¹ * (curvature + 5 * (height * component)) + (dim - 1) * (-(scale / height) * component)) =
    curvature - ((dim - 1) / height - (dim + 4) * height) * component := by
  field_simp
  linear_combination -(dim - 1) * component * hw

theorem lifted_patch_mean {dim : ℕ} (hdim : 2 ≤ dim) {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (hop : IsOpen domain) (hs : ContDiffOn ℝ smoothOrder equation domain) {point : Space 7} (hp : point ∈ levels domain equation)
    (hne : productGradient equation point ≠ 0) {direction : Space dim} (hd : ‖direction‖ = 1)
    {patch : Patch 5 7} (hat : patch.At (levels domain equation) point) {target : Patch (dim + 4) (dim + 6)}
    (hphys : target.At (liftedLevel dim domain equation) (liftAt point direction)) :
    let grad := productGradient equation point
    let normal := transport point direction grad
    normal ≠ 0 ∧ ⟪target.chart target.base, normal⟫_ℝ = 0 ∧
      (∀ index, ⟪first target.chart target.base index, normal⟫_ℝ = 0) ∧
      warp (axial point) * mean target.chart target.base normal = mean patch.chart patch.base grad - drift dim (axial point) * axial grad ∧
      ∀ other, NormalAt target other → ∃ c : ℝ, c • normal = other := by
  classical
  let grad := productGradient equation point
  let normal := transport point direction grad
  let pos := liftAt point direction
  have angleUnit := hp.2.2.1
  have hgrad : ⟪horizontal grad, horizontal point⟫_ℝ = 0 := productGradient_radial equation angleUnit
  have hn : normal ≠ 0 := by
    intro hz
    have hh : ⟪normal, normal⟫_ℝ = ⟪grad, grad⟫_ℝ := transport_inner angleUnit hd hgrad hgrad
    rw [hz, inner_zero_left] at hh
    exact hne (inner_self_eq_zero.mp hh.symm)
  have hpn : ⟪pos, normal⟫_ℝ = 0 := position_transport angleUnit hd hgrad
  obtain ⟨src, hsrc⟩ := exists_orthonormal_chart_frame hat.derivative_injective
  let vel := fun index => fderiv ℝ patch.chart patch.base (src index)
  let acc := fun index => fderiv ℝ (fderiv ℝ patch.chart) patch.base (src index) (src index)
  have info := fun index => horizontal_test_direction hp hop hs hd hat (src index)
  choose horizontalAcc hj hh using fun index => (info index).2.2
  obtain ⟨fiber, hfo, hft⟩ := fiber_orthonormal_frame (by omega : 1 ≤ dim) hd
  choose fiberAcc hfj hfh using fun index => fiber_test_direction hp hd (hfo.1 index) (hft index) grad
  let frame : Fin 5 ⊕ Fin (dim - 1) → Space (dim + 6) := Sum.elim
    (fun index => transport point direction (vel index)) (fun index => join (fiber index) (0 : Space 6))
  let bends : Fin 5 ⊕ Fin (dim - 1) → Space (dim + 6) := Sum.elim horizontalAcc fiberAcc
  have card : Fintype.card (Fin 5 ⊕ Fin (dim - 1)) = dim + 4 := by simp; omega
  have orth : Orthonormal ℝ frame := by
    apply orthonormal_iff_ite.mpr
    rintro (row | row) (col | col)
    · simpa only [frame, Sum.elim_inl, Sum.inl.injEq, transport_inner angleUnit hd (info row).1 (info col).1] using
        (show ⟪transport point direction (vel row), transport point direction (vel col)⟫_ℝ = if row = col then 1 else 0 by
          rw [transport_inner angleUnit hd (info row).1 (info col).1]; exact orthonormal_iff_ite.mp hsrc row col)
    · simpa [frame] using (inner_eq_zero_symm.mpr (fiber_transport (point := point) (vel := vel row) (hft col)))
    · simpa [frame] using (fiber_transport (point := point) (vel := vel col) (hft row))
    · simpa [frame, join_inner] using orthonormal_iff_ite.mp hfo row col
  have jets (index) : SurfaceCurveJet (liftedLevel dim domain equation) pos (frame index) (bends index) := by
    cases index with
    | inl index => exact hj index
    | inr index => exact hfj index
  have hfn (index) : ⟪frame index, normal⟫_ℝ = 0 := by
    cases index with
    | inl index => exact (transport_inner angleUnit hd (info index).1 hgrad).trans (info index).2.1
    | inr index => exact fiber_transport (hft index)
  have hfp (index) : ⟪frame index, pos⟫_ℝ = 0 := by
    cases index with
    | inl index => exact inner_eq_zero_symm.mpr (position_transport angleUnit hd (info index).1)
    | inr index => exact fiber_position (hft index)
  obtain ⟨horth, hmean⟩ := hphys.trace_curve_frame jets card orth normal hfn
  refine ⟨hn, hphys.1 ▸ hpn, fun index => horth (axis index), ?_, ?_⟩
  · have hsumm : ∑ index, ⟪horizontalAcc index, normal⟫_ℝ = (warp (axial point))⁻¹ *
        (mean patch.chart patch.base grad + 5 * (Real.tanh (axial point) * axial grad)) := by
      rw [mean_eq_sum_hessian_frame hat.smoothAt grad src (Fintype.card_fin 5) hsrc]
      change (∑ index, ⟪horizontalAcc index, transport point direction (productGradient equation point)⟫_ℝ) = _
      simp only [hh, orthonormal_iff_ite.mp hsrc, if_true, mul_one, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, grad]
      ring
    have hsumf : ∑ index, ⟪fiberAcc index, normal⟫_ℝ = ((dim : ℝ) - 1) * (-(warp (axial point) / Real.tanh (axial point)) * axial grad) := by
      change (∑ index, ⟪fiberAcc index, transport point direction grad⟫_ℝ) = _
      simp [hfh, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ dim)]
    change warp (axial point) * mean target.chart target.base normal = _
    rw [hmean, Fintype.sum_sum_type]
    change warp (axial point) * ((∑ index, ⟪horizontalAcc index, normal⟫_ℝ) + ∑ index, ⟪fiberAcc index, normal⟫_ℝ) = _
    rw [hsumm, hsumf]
    exact combine_traces (warp_pos _).ne' (tanh_pos_of_time hp.2.1).ne' (warp_sq_add_tanh_sq _) _ _ _
  · intro other hother
    apply normal_multiple_of_frame (frame := frame) (pos := pos) (by omega) orth _ hn hfp hfn
      (fun index => hphys.curve_speed_orthogonal (jets index) hother) hpn
    · change ⟪liftAt point direction, other⟫_ℝ = 0
      rw [← hphys.1]
      exact hother.2.1
    · intro hz
      have hunit : ‖pos‖ = 1 := liftAt_norm angleUnit hd
      simp [hz] at hunit

end Cartan.Cylinder
