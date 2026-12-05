import Cartan.Lib.FoldedEndpointMeridianTrace

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.FiniteSurfaceCurveTrace

open Round

variable {dim amb : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem second_axis_of_c2 {field : Space dim → E} {base : Space dim}
    (hs : ContDiffAt ℝ 2 field base) (row col : Fin dim) :
    second field base row col = fderiv ℝ (fderiv ℝ field) base (axis row) (axis col) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ field) base :=
    (hs.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  simp [second, first, fderiv_clm_apply hD (differentiableAt_const (c := axis col))]

theorem mean_in_frame {ι : Type*} [Fintype ι] {chart : Space dim → Space amb}
    {base : Space dim} (hs : ContDiffAt ℝ 2 chart base) (normal : Space amb)
    (frame : ι → Space dim) (hcard : Fintype.card ι = dim)
    (ho : Orthonormal ℝ (fun index => fderiv ℝ chart base (frame index))) :
    mean chart base normal = ∑ index, ⟪fderiv ℝ (fderiv ℝ chart) base (frame index) (frame index), normal⟫_ℝ := by
  classical
  let tangent := fderiv ℝ chart base
  let coords : Matrix (Fin dim) ι ℝ := fun row col => frame col row
  have hmetric : coordsᵀ * metric chart base * coords = 1 := by
    have he := form_matrix_in_frame frame ((innerSL ℝ).bilinearComp tangent tangent)
    change (fun row col => ⟪tangent (frame row), tangent (frame col)⟫_ℝ : Matrix ι ι ℝ) = _ at he
    exact he.symm.trans (Matrix.ext fun row col => (orthonormal_iff_ite.mp ho row col).trans (Matrix.one_apply.symm))
  have hrev := (Matrix.mul_eq_one_comm_of_card_eq ι (Fin dim) ℝ (hcard.trans (Fintype.card_fin dim).symm)).mp hmetric
  have hinv : (metric chart base)⁻¹ = coords * coordsᵀ := Matrix.inv_eq_left_inv (by simpa [Matrix.mul_assoc] using hrev)
  let form : Space dim →L[ℝ] Space dim →L[ℝ] ℝ := ((innerSL ℝ normal).postcomp (Space dim)).comp (fderiv ℝ (fderiv ℝ chart) base)
  have hform : (Matrix.of fun row col => form (axis row) (axis col)) = secondForm chart base normal := by
    ext row col
    rw [secondForm, second_axis_of_c2 hs]
    change ⟪normal, _⟫_ℝ = _
    exact real_inner_comm _ normal
  rw [mean, shape, hinv, ← Matrix.trace_mul_cycle coordsᵀ (secondForm chart base normal) coords]
  have h := form_matrix_in_frame frame form
  rw [hform] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro index _
  change ⟪normal, _⟫_ℝ = _
  exact real_inner_comm _ normal

variable {curve : ℝ → E} {point speed accel : E}

theorem comp_curve (jet : CurveJet curve point speed accel) {field : E → F} (hs : ContDiffAt ℝ 2 field point) :
    CurveJet (field ∘ curve) (field point) (fderiv ℝ field point speed)
      (fderiv ℝ (fderiv ℝ field) point speed speed + fderiv ℝ field point accel) := by
  obtain ⟨vel, hv, hd, ha⟩ := jet.differential
  have hc : Tendsto curve (𝓝 0) (𝓝 point) := jet.at_zero ▸ jet.velocity.continuousAt.tendsto
  have hnear := hc.eventually ((hs.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).eventually (by simp))
  have hD : DifferentiableAt ℝ (fderiv ℝ field) point :=
    (hs.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  refine ⟨congrArg field jet.at_zero, fun step => fderiv ℝ field (curve step) (vel step), by simp only [jet.at_zero, hv], ?_, ?_⟩
  · filter_upwards [hd, hnear] with step hstep hsmooth using
      (hsmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt step hstep
  · have hD' := (jet.at_zero.symm ▸ hD).hasFDerivAt.comp_hasDerivAt 0 jet.velocity
    simpa only [Function.comp_apply, jet.at_zero, hv] using hD'.clm_apply ha

end Cartan.FiniteSurfaceCurveTrace
