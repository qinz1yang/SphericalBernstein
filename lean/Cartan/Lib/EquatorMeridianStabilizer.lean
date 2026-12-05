import Cartan.Lib.CartanOrbitBlocks

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.EquatorMeridianStabilizer

open Round Polar

def axialSign {dim : ℕ} (pos : Fin dim) : ℝ := if pos.val = 0 then 1 else -1

def turnSign (pole pos : Fin 3) : ℝ := if pos = pole then 1 else -1

def axialMotion (dim : ℕ) : Matrix.orthogonalGroup (Fin dim) ℝ :=
  ⟨Matrix.diagonal axialSign, (Matrix.mem_orthogonalGroup_iff _ _).mpr (by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext pos
    by_cases hz : pos.val = 0 <;> simp [axialSign, hz])⟩

def turnMotion (pole : Fin 3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.diagonal (turnSign pole), Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨
    (Matrix.mem_orthogonalGroup_iff _ _).mpr (by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext pos
      by_cases hh : pos = pole <;> simp [turnSign, hh]), by
      rw [Matrix.det_diagonal]
      fin_cases pole <;> norm_num [Fin.prod_univ_succ, turnSign]⟩⟩

def blockSigns (pole : Fin 3) : Fin 6 → ℝ :=
  ![1, 1, turnSign pole 0 * turnSign pole 1, turnSign pole 0 * turnSign pole 2,
    turnSign pole 1 * turnSign pole 2, 1]

def multiplier (dim : ℕ) (pole : Fin 3) : Fin (dim + 6) → ℝ :=
  Fin.addCases axialSign (blockSigns pole)

def masked {dim : ℕ} (pole : Fin 3) (point : Vec (dim + 6)) : Vec (dim + 6) :=
  WithLp.toLp 2 (fun index => multiplier dim pole index * point index)

private def matrixPart {dim : ℕ} (point : Vec (dim + 6)) : Vec 5 :=
  WithLp.toLp 2 (fun index => point (Fin.natAdd dim index.castSucc))

set_option maxHeartbeats 800000 in
theorem motion_eq_masked {dim : ℕ} (pole : Fin 3) (point : Vec (dim + 6)) :
    act (turnMotion pole) (axialMotion dim) point = masked pole point := by
  apply (coordinates dim).injective
  rw [coordinates_act]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro pos
    change ((Matrix.diagonal axialSign).mulVec _ pos) = multiplier dim pole (Fin.castAdd 6 pos) * _
    rw [Matrix.mulVec_diagonal]
    simp only [multiplier, Fin.addCases_left]
    rfl
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      change Matrix.diagonal (turnSign pole) * frameMatrix (matrixPart point) *
        (Matrix.diagonal (turnSign pole))ᵀ = frameMatrix (matrixPart (masked pole point))
      rw [Matrix.diagonal_transpose]
      ext row col
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases pole <;> fin_cases row <;> fin_cases col <;>
        norm_num [frameMatrix, matrixPart, masked, multiplier, blockSigns, turnSign] <;> ring
    · change point (Fin.natAdd dim (5 : Fin 6)) = multiplier dim pole (Fin.natAdd dim 5) * _
      simp [multiplier, blockSigns]
      rfl

theorem masked_section {dim : ℕ} (pole : Fin 3) (coord : Vec 4) :
    masked pole (sectionPoint dim coord) = sectionPoint dim coord := by
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun pos => ?_) (fun pos => ?_) index
  · by_cases hz : pos.val = 0 <;> simp [masked, multiplier, axialSign, sectionPoint, join, hz]
  · fin_cases pos <;> simp [masked, multiplier, blockSigns, sectionPoint, join]

theorem masked_axis {dim : ℕ} (pole : Fin 3) (index : Fin (dim + 6)) :
    masked pole (axis index) = multiplier dim pole index • axis index := by
  apply PiLp.ext
  intro pos
  by_cases hh : pos = index <;> simp [masked, axis, hh]

end Cartan.EquatorMeridianStabilizer
