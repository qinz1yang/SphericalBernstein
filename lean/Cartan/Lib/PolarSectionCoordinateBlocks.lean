import Cartan.Lib.CartanOrbitSection

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.Polar

open Cartan.Round

def axialRay (dim : ℕ) (radius : ℝ) : Vec dim :=
  WithLp.toLp 2 (fun index : Fin dim => if index.val = 0 then radius else 0)

theorem norm_axialRay {dim : ℕ} (hdim : 1 ≤ dim) (radius : ℝ) :
    ‖axialRay dim radius‖ = |radius| := by
  cases dim with
  | zero => omega
  | succ size => simp [axialRay, EuclideanSpace.norm_eq, Fin.sum_univ_succ,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

theorem split_join_vectors {left right : ℕ} (front : Vec left) (back : Vec right) :
    split left right (join front back) = WithLp.toLp 2 (front, back) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro index
    change Fin.addCases (motive := fun _ => ℝ) (fun idx => front idx) (fun idx => back idx)
      (Fin.castAdd right index) = front index
    simp
  · apply PiLp.ext
    intro index
    change Fin.addCases (motive := fun _ => ℝ) (fun idx => front idx) (fun idx => back idx)
      (Fin.natAdd left index) = back index
    simp

theorem coordinates_section_blocks (dim : ℕ) (coord : Space 4) :
    coordinates dim (sectionPoint dim coord) = WithLp.toLp 2 (axialRay dim (coord 2),
      WithLp.toLp 2 (frame !₂[coord 0, coord 1, 0, 0, 0], coord 3)) := by
  unfold coordinates sectionPoint
  simp only [LinearIsometryEquiv.trans_apply, split_join_vectors]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply congrArg frame
      apply PiLp.ext
      intro index
      fin_cases index <;> rfl
    · rfl

theorem section_frame_diagonal (coord : Space 4) :
    (frame !₂[coord 0, coord 1, 0, 0, 0]).val = Matrix.diagonal (eigenvalues coord) := by
  have div_two (value : ℝ) : value / √2 = value * √2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have div_six (value : ℝ) : value / √6 = value * √6 / 6 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  change frameMatrix _ = _
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [frameMatrix, eigenvalues, Matrix.diagonal_apply, div_two, div_six]

theorem norm_sectionPoint {dim : ℕ} (hdim : 1 ≤ dim) (coord : Space 4) :
    ‖sectionPoint dim coord‖ = ‖coord‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (coordinates dim).norm_map, coordinates_section_blocks, WithLp.prod_norm_sq_eq_of_L2]
  change ‖axialRay dim (coord 2)‖ ^ 2 +
    ‖WithLp.toLp 2 (frame !₂[coord 0, coord 1, 0, 0, 0], coord 3)‖ ^ 2 = _
  rw [norm_axialRay hdim, WithLp.prod_norm_sq_eq_of_L2]
  change |coord 2| ^ 2 + (‖frame !₂[coord 0, coord 1, 0, 0, 0]‖ ^ 2 + ‖coord 3‖ ^ 2) = _
  rw [frame.norm_map, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_four]
  norm_num [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring

theorem act_eq_section_iff {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) (point : Vec (dim + 6)) (coord : Space 4) :
    act rotation orthogonal point = sectionPoint dim coord ↔
      WithLp.toLp 2 (orthogonal.val.mulVec (coordinates dim point).fst.ofLp) = axialRay dim (coord 2) ∧
      (conjugate rotation (coordinates dim point).snd.fst).val = Matrix.diagonal (eigenvalues coord) ∧
      (coordinates dim point).snd.snd = coord 3 := by
  calc
    _ ↔ coordinates dim (act rotation orthogonal point) = coordinates dim (sectionPoint dim coord) :=
      (coordinates dim).injective.eq_iff.symm
    _ ↔ _ := by
      rw [coordinates_section_blocks]
      unfold act
      rw [(coordinates dim).apply_symm_apply]
      simp only [(WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq, Subtype.ext_iff,
        section_frame_diagonal]

end Cartan.Polar
