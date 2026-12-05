import Mathlib
import Cartan.Defs
import Cartan.Lib.SpectralFormIndex
import Cartan.Spec.spectral_inertia_of_diagonal_minorant

namespace Cartan.Proof

open Matrix

namespace InertiaOfDiagonalMinorant

lemma value_congr {size : ℕ} (M S : Matrix (Fin size) (Fin size) ℝ) (w : Fin size → ℝ) :
    Cartan.Spectral.matrixValue M (S *ᵥ w) = w ⬝ᵥ ((Sᵀ * M * S) *ᵥ w) := by
  unfold Cartan.Spectral.matrixValue
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w Sᵀ,
    Matrix.vecMul_transpose]

lemma value_ge {size : ℕ} (M S : Matrix (Fin size) (Fin size) ℝ) (d : Fin size → ℝ)
    (hK : (Sᵀ * M * S - Matrix.diagonal d).PosSemidef) (w : Fin size → ℝ) :
    ∑ i, d i * w i ^ 2 ≤ Cartan.Spectral.matrixValue M (S *ᵥ w) := by
  rw [value_congr]
  have h := hK.dotProduct_mulVec_nonneg w
  have hs : star w = w := funext fun i => star_trivial (w i)
  rw [hs, Matrix.sub_mulVec, dotProduct_sub] at h
  have hD : w ⬝ᵥ (Matrix.diagonal d *ᵥ w) = ∑ i, d i * w i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end InertiaOfDiagonalMinorant

open InertiaOfDiagonalMinorant in
theorem spectral_inertia_of_diagonal_minorant :
    Cartan.Spec.spectral_inertia_of_diagonal_minorant := by
  intro size M S d hdet hK
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hunit
  have hinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hunit
  constructor
  · -- upper bound on the negative index
    rintro ⟨P, _hfin, hrank, hneg⟩
    let f : (Fin size → ℝ) →ₗ[ℝ] ({i // d i < 0} → ℝ) :=
      (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // d i < 0} → Fin size)) ∘ₗ (S⁻¹).mulVecLin
    have hinj : Function.Injective (f ∘ₗ P.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      set v : Fin size → ℝ := (a : Fin size → ℝ) with hv
      set w : Fin size → ℝ := S⁻¹ *ᵥ v with hw
      have hzero : ∀ i, d i < 0 → w i = 0 := by
        intro i hi
        have := congrFun ha ⟨i, hi⟩
        simpa [f, LinearMap.funLeft_apply, Matrix.mulVecLin_apply] using this
      have hSw : S *ᵥ w = v := by
        rw [hw, Matrix.mulVec_mulVec, hSinv, Matrix.one_mulVec]
      have hnn : 0 ≤ ∑ i, d i * w i ^ 2 := by
        apply Finset.sum_nonneg
        intro i _
        by_cases hi : d i < 0
        · rw [hzero i hi]; simp
        · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
      have hge := value_ge M S d hK w
      rw [hSw] at hge
      by_contra hne
      have hv0 : v ≠ 0 := by
        intro h0
        apply hne
        exact Subtype.ext h0
      have := hneg v a.2 hv0
      linarith
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, hrank] at hle
    omega
  · -- the positive plane
    let ext : ({i // 0 < d i} → ℝ) →ₗ[ℝ] (Fin size → ℝ) :=
      { toFun := fun c i => if h : 0 < d i then c ⟨i, h⟩ else 0
        map_add' := by
          intro a b; funext i; by_cases h : 0 < d i <;> simp [h]
        map_smul' := by
          intro r a; funext i; by_cases h : 0 < d i <;> simp [h] }
    have hext : ∀ c i, ext c i = if h : 0 < d i then c ⟨i, h⟩ else 0 := fun _ _ => rfl
    let g := S.mulVecLin ∘ₗ ext
    have hginj : Function.Injective g := by
      intro a b hab
      have h1 : S *ᵥ ext a = S *ᵥ ext b := by simpa [g] using hab
      have h2 : ext a = ext b := by
        have := congrArg (fun x => S⁻¹ *ᵥ x) h1
        simpa [Matrix.mulVec_mulVec, hinvS] using this
      funext j
      have := congrFun h2 j.1
      simpa [hext, j.2] using this
    refine ⟨LinearMap.range g, inferInstance, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hginj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_subtype]
    · intro v hv hv0
      obtain ⟨c, rfl⟩ := hv
      set w := ext c with hw
      have hgc : g c = S *ᵥ w := rfl
      rw [hgc] at hv0 ⊢
      have hw0 : w ≠ 0 := by
        intro h0; apply hv0; rw [h0, Matrix.mulVec_zero]
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw0
      have hdi : 0 < d i := by
        by_contra hneg
        apply hi
        rw [hw, hext]
        simp [hneg]
      have hpos : 0 < ∑ i, d i * w i ^ 2 := by
        apply Finset.sum_pos'
        · intro j _
          by_cases hj : 0 < d j
          · exact mul_nonneg hj.le (sq_nonneg _)
          · have : w j = 0 := by rw [hw, hext]; simp [hj]
            rw [this]; simp
        · exact ⟨i, Finset.mem_univ _, mul_pos hdi (by positivity)⟩
      have hge := value_ge M S d hK w
      show -Cartan.Spectral.matrixValue M (S *ᵥ w) < 0
      linarith

end Cartan.Proof
