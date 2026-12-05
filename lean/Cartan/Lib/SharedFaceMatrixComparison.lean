import Mathlib
import Cartan.Proof.spectral_inertia_of_diagonal_minorant
import Cartan.Lib.CellSchurMoments

noncomputable section

open Matrix

namespace Cartan.SharedFaceMatrixComparison

abbrev restrictFaces {mesh : Mesh} := @CellSchurMoments.gatherFaces mesh

theorem assembled_value {mesh : Mesh} (blocks : Cell mesh → SqMat 4) (values : Coords mesh.faces) :
    Spectral.matrixValue (assembledFaces blocks) values =
      ∑ cell, quadratic (blocks cell) (restrictFaces cell values) := by
  classical
  simp only [Spectral.matrixValue, assembledFaces, quadratic, dotProduct, Matrix.mulVec,
    Matrix.of_apply, restrictFaces, CellSchurMoments.gatherFaces, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin mesh.faces)))
    (t := (Finset.univ : Finset (Cell mesh)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin mesh.faces)))
    (t := (Finset.univ : Finset (Fin 4)))]
  apply Finset.sum_congr rfl
  intro cell _
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro first _
  by_cases hr : cell.faceId row = some first.val <;>
    by_cases hc : cell.faceId col = some second.val <;> simp [hr, hc]

theorem restrictFaces_of_id {mesh : Mesh} {cell : Cell mesh} {side : Fin 4}
    {index : Fin mesh.faces} (h : cell.faceId side = some index.val) (values : Coords mesh.faces) :
    restrictFaces cell values side = values index := by
  classical
  simp [restrictFaces, CellSchurMoments.gatherFaces, h, Fin.val_inj]

theorem restrictFaces_of_none {mesh : Mesh} {cell : Cell mesh} {side : Fin 4}
    (h : cell.faceId side = none) (values : Coords mesh.faces) : restrictFaces cell values side = 0 := by
  simp [restrictFaces, CellSchurMoments.gatherFaces, h]

theorem indexAtMost_of_linear_lower {Source Target : Type*} [AddCommGroup Source]
    [Module ℝ Source] [AddCommGroup Target] [Module ℝ Target] {count : ℕ}
    {lower : Target → ℝ} {value : Source → ℝ} (trace : Source →ₗ[ℝ] Target)
    (zero : 0 ≤ lower 0) (bound : ∀ test, lower (trace test) ≤ value test)
    (index : Spectral.IndexAtMost lower count) : Spectral.IndexAtMost value count := by
  rintro ⟨plane, hfinite, rank, negative⟩
  let transfer := trace.comp plane.subtype
  have inj : Function.Injective transfer := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro vector kernel
    by_contra ne
    have nonzero : (vector : Source) ≠ 0 := fun h => ne (Subtype.ext h)
    have image : trace (vector : Source) = 0 := kernel
    have := bound (vector : Source)
    rw [image] at this
    exact (negative _ vector.property nonzero).not_ge (zero.trans this)
  apply index
  refine ⟨LinearMap.range transfer, Module.Finite.range transfer, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, rank]
  · rintro point ⟨vector, rfl⟩ nonzero
    have hv : (vector : Source) ≠ 0 := by
      intro hz
      apply nonzero
      change trace (vector : Source) = 0
      rw [hz, map_zero]
    exact (bound _).trans_lt (negative _ vector.property hv)

theorem indexAtMost_lowerInertia {size count : ℕ} (matrix : SqMat size) (small : count < size)
    (cert : lowerInertia matrix count) : Spectral.IndexAtMost (Spectral.matrixValue matrix) count := by
  classical
  obtain ⟨basis, regular, bound⟩ := cert
  let cut : Fin size := ⟨count, small⟩
  have counted : Finset.univ.filter (fun index : Fin size =>
      (if index.val < count then (-1 : ℝ) else 1) < 0) = Finset.Iio cut := by
    ext index
    by_cases hi : index.val < count <;> simp [hi, Fin.lt_def, cut]
  have result := (Proof.spectral_inertia_of_diagonal_minorant size matrix basis _ regular bound).1
  rwa [counted, Fin.card_Iio] at result

theorem indexAtMost_of_cell_bounds {mesh : Mesh} {Space : Type*} [AddCommGroup Space]
    [Module ℝ Space] (blocks : Cell mesh → SqMat 4) (energy : Cell mesh → Space → ℝ)
    (trace : Space →ₗ[ℝ] Coords mesh.faces) (cert : lowerInertia (assembledFaces blocks) 2)
    (bound : ∀ cell test, quadratic (blocks cell) (restrictFaces cell (trace test)) ≤ energy cell test) :
    Spectral.IndexAtMost (fun test => ∑ cell, energy cell test) 2 := by
  apply indexAtMost_of_linear_lower trace (lower := Spectral.matrixValue (assembledFaces blocks))
  · simp [Spectral.matrixValue]
  · intro test
    rw [assembled_value]
    exact Finset.sum_le_sum fun cell _ => bound cell test
  · exact indexAtMost_lowerInertia _ (by cases mesh <;> simp [Mesh.faces]) cert

end Cartan.SharedFaceMatrixComparison
