import Cartan.Lib.CartanOrbitSection

noncomputable section

open scoped ContDiff Matrix

namespace Cartan.Polar

open Cartan.Round

theorem split_join_blocks {left right : ℕ} (front : Space left) (back : Space right) :
    split left right (join front back) = WithLp.toLp 2 (front, back) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro index
    change Fin.addCases (motive := fun _ => ℝ) (fun pos => front pos) (fun pos => back pos)
      (Fin.castAdd right index) = front index
    simp
  · apply PiLp.ext
    intro index
    change Fin.addCases (motive := fun _ => ℝ) (fun pos => front pos) (fun pos => back pos)
      (Fin.natAdd left index) = back index
    simp

theorem sectionPoint_axial_block (dim : ℕ) (coord : Space 4) :
    (coordinates dim (sectionPoint dim coord)).fst =
      WithLp.toLp 2 (fun index : Fin dim => if index.val = 0 then coord 2 else 0) := by
  change ((split dim 6) (join _ _)).fst = _
  rw [split_join_blocks]
  rfl

theorem sectionPoint_height_block (dim : ℕ) (coord : Space 4) :
    (coordinates dim (sectionPoint dim coord)).snd.snd = coord 3 := by
  change lastCoord ((split 5 1) ((split dim 6) (join _ _)).snd).snd = _
  rw [split_join_blocks]
  rfl

theorem sectionPoint_diagonal_block (dim : ℕ) (coord : Space 4) :
    (coordinates dim (sectionPoint dim coord)).snd.fst.val = Matrix.diagonal (eigenvalues coord) := by
  change (frame ((split 5 1) ((split dim 6) (join _ _)).snd).fst).val = _
  rw [split_join_blocks]
  have hframe : ((split 5 1) (!₂[coord 0, coord 1, 0, 0, 0, coord 3] : Space 6)).fst =
      !₂[coord 0, coord 1, 0, 0, 0] := by
    ext index
    fin_cases index <;> rfl
  change (frame ((split 5 1) (!₂[coord 0, coord 1, 0, 0, 0, coord 3] : Space 6)).fst).val = _
  rw [hframe]
  change frameMatrix _ = _
  have hcoeff (value rad : ℝ) : value * √rad / rad = value / √rad := by
    rw [mul_div_assoc, Real.sqrt_div_self']
    ring
  ext row col
  fin_cases row <;> fin_cases col <;> norm_num [frameMatrix, eigenvalues, Matrix.diagonal, hcoeff]

theorem contDiff_sectionPoint (dim : ℕ) : ContDiff ℝ smoothOrder (sectionPoint dim) := by
  apply contDiff_euclidean.mpr
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun index => ?_) (fun index => ?_) index
  · by_cases hzero : index.val = 0 <;> simp [sectionPoint, join, hzero] <;> fun_prop
  · fin_cases index <;> simp [sectionPoint, join] <;> fun_prop

end Cartan.Polar
