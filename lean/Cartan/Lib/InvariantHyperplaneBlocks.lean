import Cartan.Lib.SignedSphericalVariation

noncomputable section

namespace Cartan.Polar

open scoped InnerProductSpace Matrix.Norms.Frobenius
open Set

abbrev CoordinateBlocks (dim : ℕ) := (Fin dim → ℝ) × traceFree × ℝ

def blockVector (dim : ℕ) : CoordinateBlocks dim ≃ₗ[ℝ] Vec (dim + 6) :=
  (((WithLp.linearEquiv 2 ℝ (Fin dim → ℝ)).symm.prodCongr
    (WithLp.linearEquiv 2 ℝ (traceFree × ℝ)).symm).trans
    (WithLp.linearEquiv 2 ℝ _).symm).trans (coordinates dim).symm.toLinearEquiv

def blockAction {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) :
    CoordinateBlocks dim →ₗ[ℝ] CoordinateBlocks dim where
  toFun point := (orthogonal.val.mulVec point.1, conjugate rotation point.2.1, point.2.2)
  map_add' first second := by
    apply Prod.ext
    · exact Matrix.mulVec_add orthogonal.val first.1 second.1
    apply Prod.ext
    · apply Subtype.ext
      change _ * (first.2.1.val + second.2.1.val) * _ = _
      rw [Matrix.mul_add, Matrix.add_mul]
      rfl
    · rfl
  map_smul' scalar point := by
    apply Prod.ext
    · exact Matrix.mulVec_smul orthogonal.val scalar point.1
    apply Prod.ext
    · apply Subtype.ext
      change _ * (scalar • point.2.1.val) * _ = scalar • (_ * _ * _)
      rw [Matrix.mul_smul, Matrix.smul_mul]
    · rfl

theorem act_blockVector {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) (point : CoordinateBlocks dim) :
    act rotation orthogonal (blockVector dim point) =
      blockVector dim (blockAction rotation orthogonal point) := by
  unfold act
  change (coordinates dim).symm _ = (coordinates dim).symm _
  simp [blockVector, blockAction]

theorem blockVector_height {dim : ℕ} (point : Vec (dim + 6)) :
    ((blockVector dim).symm point).2.2 = Round.nonaxial dim point (Fin.last 5) := by
  rfl

end Cartan.Polar
