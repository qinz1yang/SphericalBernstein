import Mathlib

/-!
Entrywise derivative of the inverse of a matrix-valued function of one real variable.
-/

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.NormalTube

variable {n : ℕ}

theorem hasDerivAt_matrix_of_entries {g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) t₀) : HasDerivAt g g' t₀ := by
  have e : g = fun t => ∑ i, ∑ j, g t i j • Matrix.single i j (1 : ℝ) := by
    funext t; exact Matrix.matrix_eq_sum_single (g t) |>.trans (by simp [Matrix.smul_single])
  have e' : g' = ∑ i, ∑ j, g' i j • Matrix.single i j (1 : ℝ) := by
    exact Matrix.matrix_eq_sum_single g' |>.trans (by simp [Matrix.smul_single])
  rw [e, e']
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hg i j).smul_const _

/-- The entry map of matrices as a continuous linear map. -/
def entryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem entryCLM_apply (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) : entryCLM i j M = M i j := rfl

theorem hasDerivAt_inv_entry {g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g' : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) t₀) (hdet : IsUnit (g t₀).det)
    (i j : Fin n) :
    HasDerivAt (fun t => (g t)⁻¹ i j) ((-((g t₀)⁻¹ * g' * (g t₀)⁻¹)) i j) t₀ := by
  have hgd := hasDerivAt_matrix_of_entries hg
  have hu : IsUnit (g t₀) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  obtain ⟨U, hU⟩ := hu
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hinv
  have hcomp := hinv.comp_hasDerivAt t₀ hgd
  have hent := (entryCLM i j).hasFDerivAt.comp_hasDerivAt t₀ hcomp
  have e1 : (fun t => (g t)⁻¹ i j) = (entryCLM i j) ∘ (Ring.inverse ∘ g) := by
    funext t; simp [entryCLM_apply, Matrix.nonsing_inv_eq_ringInverse]
  rw [e1]
  convert hent using 1
  have hUinv : ((U⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) = (g t₀)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hU, Ring.inverse_unit]
  simp only [hUinv, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  rfl

end Cartan.NormalTube
