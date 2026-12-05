import Cartan.Proof.spectral_inertia_of_diagonal_minorant

noncomputable section

namespace Cartan.CylinderNodalInertia

open Spectral

theorem plane_of_lowerInertia {size negative : ℕ} {matrix : SqMat size}
    (cert : lowerInertia matrix negative) :
    HasNegativePlane (fun coeff => -matrixValue matrix coeff) (size - negative) := by
  classical
  obtain ⟨basis, hdet, hpsd⟩ := cert
  let diag (index : Fin size) : ℝ := if index.val < negative then -1 else 1
  have plane := (Proof.spectral_inertia_of_diagonal_minorant size matrix basis diag hdet hpsd).2
  have card : (Finset.univ.filter (fun index : Fin size => 0 < diag index)).card =
      size - negative := by
    let equiv : {index : Fin size // 0 < diag index} ≃ Fin (size - negative) :=
      { toFun := fun index => ⟨index.val.val - negative, by
          have hn : negative ≤ index.val.val := by
            by_contra! h
            have hp := index.property
            norm_num [diag, h] at hp
          have := index.val.isLt
          omega⟩
        invFun := fun index => ⟨⟨negative + index.val, by have := index.isLt; omega⟩, by
          simp [diag]⟩
        left_inv := fun index => by
          have hn : negative ≤ index.val.val := by
            by_contra! h
            have hp := index.property
            norm_num [diag, h] at hp
          apply Subtype.ext
          apply Fin.ext
          dsimp
          omega
        right_inv := fun index => by ext; simp }
    rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_fin]
  rwa [card] at plane

theorem map_plane {Source Target : Type*} [AddCommGroup Source] [Module ℝ Source]
    [AddCommGroup Target] [Module ℝ Target] {sourceValue : Source → ℝ}
    {targetValue : Target → ℝ} {count : ℕ} (trial : Source →ₗ[ℝ] Target)
    (zeroValue : targetValue 0 = 0) (compare : ∀ coeff, targetValue (trial coeff) ≤ sourceValue coeff)
    (plane : HasNegativePlane sourceValue count) : HasNegativePlane targetValue count := by
  obtain ⟨space, hfin, hrank, hneg⟩ := plane
  let restriction := trial.comp space.subtype
  have hinj : Function.Injective restriction := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro coeff hzero
    by_contra hn
    have hv := hneg coeff.val coeff.property (fun he => hn (Subtype.ext he))
    have hle := compare coeff.val
    change trial coeff.val = 0 at hzero
    rw [hzero, zeroValue] at hle
    linarith
  refine ⟨LinearMap.range restriction, inferInstance, ?_, ?_⟩
  · exact (LinearMap.finrank_range_of_inj hinj).trans hrank
  · rintro _ ⟨coeff, rfl⟩ hne
    exact lt_of_le_of_lt (compare coeff.val) (hneg _ coeff.property fun he =>
      hne (by change trial coeff.val = 0; rw [he, map_zero]))

end Cartan.CylinderNodalInertia
