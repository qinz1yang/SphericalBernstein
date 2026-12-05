import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

noncomputable section

open Matrix
open scoped Matrix

namespace Cartan.CertifiedFaceInertia

variable {Space : Type*} [AddCommGroup Space] [Module ℝ Space]

theorem indexAtMost_of_kernel {value : Space → ℝ} {count : ℕ}
    (slots : Space →ₗ[ℝ] Coords count) (kernel : ∀ test, slots test = 0 → 0 ≤ value test) :
    Spectral.IndexAtMost value count := by
  rintro ⟨plane, _, dimension, negative⟩
  let restrict := slots.comp plane.subtype
  have injective : Function.Injective restrict := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro vector zeroSlots
    by_contra nonzero
    exact (negative _ vector.property (by simpa using nonzero)).not_ge
      (kernel vector zeroSlots)
  have bound := LinearMap.finrank_le_finrank_of_injective injective
  change Module.finrank ℝ plane ≤ Module.finrank ℝ (Fin count → ℝ) at bound
  simp [dimension] at bound

theorem indexAtMost_of_lowerInertia {size count : ℕ} {matrix : SqMat size}
    (certificate : lowerInertia matrix count) (traceMap : Space →ₗ[ℝ] Coords size)
    {value : Space → ℝ} (minorant : ∀ test, quadratic matrix (traceMap test) ≤ value test) :
    Spectral.IndexAtMost value count := by
  obtain ⟨basis, nonsingular, positive⟩ := certificate
  let coords := basis⁻¹.mulVecLin.comp traceMap
  let slots : Space →ₗ[ℝ] Coords count := LinearMap.pi fun slot =>
    if inside : slot.val < size then (LinearMap.proj (R := ℝ) (φ := fun _ : Fin size => ℝ)
      ⟨slot.val, inside⟩).comp coords else 0
  apply indexAtMost_of_kernel slots
  intro test zeroSlots
  let vec := coords test
  have vanishes (index : Fin size) (before : index.val < count) : vec index = 0 := by
    have h := congrFun zeroSlots ⟨index.val, before⟩
    simpa [slots, index.isLt, vec] using h
  let diag : SqMat size := diagonal fun index => if index.val < count then (-1 : ℝ) else 1
  have nonnegative : 0 ≤ quadratic diag vec := by
    unfold quadratic dotProduct
    apply Finset.sum_nonneg
    intro index _
    by_cases before : index.val < count
    · simp [vanishes index before]
    · simp [diag, mulVec_diagonal, before, mul_self_nonneg]
  have lower := positive.dotProduct_mulVec_nonneg vec
  change 0 ≤ star vec ⬝ᵥ ((basisᵀ * matrix * basis - diag) *ᵥ vec) at lower
  have reconstruct : basis *ᵥ vec = traceMap test := by
    change basis *ᵥ (basis⁻¹ *ᵥ traceMap test) = traceMap test
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nonsingular), one_mulVec]
  simp only [star_trivial, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose] at lower
  change 0 ≤ vec ⬝ᵥ diag *ᵥ vec at nonnegative
  rw [← dotProduct_mulVec, reconstruct] at lower
  simp only [← dotProduct_mulVec] at lower
  exact (nonnegative.trans (sub_nonneg.mp lower)).trans (minorant test)

def incidence {mesh : Mesh} (cell : Cell mesh) : Matrix (Fin 4) (Fin mesh.faces) ℝ :=
  Matrix.of fun face slot => if cell.faceId face = some slot.val then 1 else 0

theorem assembled_eq_sum {mesh : Mesh} (blocks : Cell mesh → SqMat 4) :
    assembledFaces blocks = ∑ cell, (incidence cell)ᵀ * blocks cell * incidence cell := by
  classical
  ext first second
  simp only [assembledFaces, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro cell _
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, incidence, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  split_ifs <;> simp_all

theorem quadratic_assembled {mesh : Mesh} (blocks : Cell mesh → SqMat 4) (faces : Coords mesh.faces) :
    quadratic (assembledFaces blocks) faces =
      ∑ cell, quadratic (blocks cell) (incidence cell *ᵥ faces) := by
  classical
  rw [assembled_eq_sum]
  simp only [quadratic, Matrix.sum_mulVec, dotProduct_sum, ← mulVec_mulVec]
  apply Finset.sum_congr rfl
  intro cell _
  rw [dotProduct_mulVec, vecMul_transpose]

theorem indexAtMost_of_cell_minorants {mesh : Mesh} {blocks : Cell mesh → SqMat 4}
    {value : Space → ℝ} (faceMeans : Space →ₗ[ℝ] Coords mesh.faces)
    (cellValue : Cell mesh → Space → ℝ)
    (localBound : ∀ cell test, quadratic (blocks cell) (incidence cell *ᵥ faceMeans test) ≤
      cellValue cell test) (total : ∀ test, ∑ cell, cellValue cell test ≤ value test)
    {count : ℕ} (certificate : lowerInertia (assembledFaces blocks) count) :
    Spectral.IndexAtMost value count := by
  apply indexAtMost_of_lowerInertia certificate faceMeans
  intro test
  rw [quadratic_assembled]
  exact (Finset.sum_le_sum fun cell _ => localBound cell test).trans (total test)

end Cartan.CertifiedFaceInertia
