import Mathlib

/-!
Jacobi's formula: the derivative of the determinant of a matrix-valued map with invertible
value is `det M • ∑ i j, M⁻¹ j i • M' i j`.
-/

noncomputable section

open scoped Matrix

namespace Cartan.GaussianSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem det_updateCol_expand (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (b : Fin n → ℝ) :
    (A.updateCol i b).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ((∏ j ∈ Finset.univ.erase i, A (σ j) j) * b (σ i)) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Matrix.updateCol_apply, ite_true]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj)]

theorem hasFDerivAt_det {M : E → Matrix (Fin n) (Fin n) ℝ} {M' : Fin n → Fin n → (E →L[ℝ] ℝ)}
    {x : E} (hM : ∀ i j, HasFDerivAt (fun y => M y i j) (M' i j) x) (hdet : IsUnit (M x).det) :
    HasFDerivAt (fun y => (M y).det) ((M x).det • ∑ i, ∑ j, (M x)⁻¹ j i • M' i j) x := by
  have hexp : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, M y (σ i) i := by
    funext y; rw [Matrix.det_apply']
  rw [hexp]
  have hd := HasFDerivAt.sum (u := Finset.univ) fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i y => M y (σ i) i)
      fun i _ => hM (σ i) i).const_mul (Equiv.Perm.sign σ : ℝ)
  have hd' : HasFDerivAt (fun y => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      ∏ i, M y (σ i) i) (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) •
        ∑ i, (∏ j ∈ Finset.univ.erase i, M x (σ j) j) • M' (σ i) i) x := by
    convert hd using 1
    funext y; simp [Finset.sum_apply]
  refine hd'.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  -- the right side as a sum of determinants of column updates
  have key : ∀ i : Fin n, ((M x).updateCol i (fun k => M' k i h)).det =
      (M x).det * ∑ j, (M x)⁻¹ i j * M' j i h := by
    intro i
    rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer _ _ hdet]
    simp [Matrix.mulVec, dotProduct]
  have rhs : ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, M x (σ j) j) * M' (σ i) i h =
      ∑ i, ((M x).updateCol i (fun k => M' k i h)).det := by
    simp_rw [det_updateCol_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [rhs]
  simp_rw [key, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
