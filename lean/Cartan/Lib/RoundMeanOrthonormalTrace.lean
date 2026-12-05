import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Round

variable {dim amb : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_coord_axis (vec : Space dim) : ∑ index, vec index • axis index = vec := by
  simpa [axis, EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin dim) ℝ).sum_repr vec

theorem derivative_frame_expansion (op : Space dim →L[ℝ] E) (vec : Space dim) :
    ∑ index, vec index • op (axis index) = op vec := by
  simpa using congrArg op (sum_coord_axis vec)

theorem second_eq_hessian_axis {field : Space dim → E} {base : Space dim}
    (hs : ContDiffAt ℝ ∞ field base) (row col : Fin dim) :
    second field base row col = fderiv ℝ (fderiv ℝ field) base (axis row) (axis col) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ field) base :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  simp [second, first, fderiv_clm_apply hD (differentiableAt_const (c := axis col))]

theorem form_matrix_in_frame {ι : Type*} [Fintype ι] (frame : ι → Space dim)
    (form : Space dim →L[ℝ] Space dim →L[ℝ] ℝ) :
    let coords : Matrix (Fin dim) ι ℝ := fun row col => frame col row
    (fun row col => form (frame row) (frame col) : Matrix ι ι ℝ) =
      coordsᵀ * (Matrix.of fun row col => form (axis row) (axis col)) * coords := by
  apply Matrix.ext
  intro row col
  change form (frame row) (frame col) = ∑ outer, (∑ index, frame row index * form (axis index) (axis outer)) * frame col outer
  simp_rw [Finset.sum_mul]
  conv_lhs => rw [← sum_coord_axis (frame row), ← sum_coord_axis (frame col)]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  first | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        | rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mean_eq_sum_hessian_frame {ι : Type*} [Fintype ι] {chart : Space dim → Space amb}
    {base : Space dim} (hs : ContDiffAt ℝ ∞ chart base) (normal : Space amb)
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
    rw [secondForm, second_eq_hessian_axis hs]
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

theorem exists_orthonormal_chart_frame {chart : Space dim → Space amb} {base : Space dim}
    (hi : Function.Injective (fderiv ℝ chart base)) :
    ∃ frame : Fin dim → Space dim, Orthonormal ℝ (fun index => fderiv ℝ chart base (frame index)) := by
  let tangent := (fderiv ℝ chart base).toLinearMap
  have rank : Module.finrank ℝ (LinearMap.range tangent) = dim :=
    (LinearMap.finrank_range_of_inj hi).trans finrank_euclideanSpace_fin
  let basis := (stdOrthonormalBasis ℝ (LinearMap.range tangent)).reindex (finCongr rank)
  choose frame hframe using fun index : Fin dim => (basis index).property
  refine ⟨frame, ?_⟩
  apply orthonormal_iff_ite.mpr
  intro row col
  change ⟪tangent (frame row), tangent (frame col)⟫_ℝ = _
  rw [hframe, hframe]
  exact basis.inner_eq_ite row col

end Cartan.Round
