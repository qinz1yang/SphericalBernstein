import Mathlib
import Cartan.Lib.SpectralFormIndex

noncomputable section

namespace Cartan.Spectral

open scoped InnerProductSpace

variable {Energy Mass : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [NormedAddCommGroup Mass] [InnerProductSpace ℝ Mass]

theorem massForm_nonneg_of_complement_bound (inclusion : Energy →L[ℝ] Mass)
    (solve : Mass →L[ℝ] Energy) (shifted : Energy →L[ℝ] Energy →L[ℝ] ℝ)
    (hnonneg : ∀ x, 0 ≤ shifted x x) (hsym : ∀ x y, shifted x y = shifted y x)
    (hweak : ∀ load test, shifted (solve load) test = inner ℝ load (inclusion test))
    (factor : ℝ) (state : Energy) (hbound : factor * inner ℝ (inclusion state)
      (inclusion (solve (inclusion state))) ≤ ‖inclusion state‖ ^ 2) :
    0 ≤ shifted state state - factor * ‖inclusion state‖ ^ 2 := by
  by_cases hfactor : 0 ≤ factor
  · have h := hnonneg (state - factor • solve (inclusion state))
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul] at h
    rw [hsym state (solve (inclusion state))] at h
    simp only [hweak, real_inner_self_eq_norm_sq] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hbound hfactor]
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hfactor)
      (sq_nonneg _)).trans (hnonneg state))

theorem hasNegativePlane_iff_le_projected_finrank (inclusion : Energy →L[ℝ] Mass)
    (solve : Mass →L[ℝ] Energy) (hinj : Function.Injective solve)
    (modes : Submodule ℝ Mass) [FiniteDimensional ℝ modes] (value : Energy → ℝ)
    (hnonneg : ∀ state, inclusion state ∈ modesᗮ → 0 ≤ value state)
    (hneg : ∀ load ∈ modes, load ≠ 0 → value (solve load) < 0) (count : ℕ) :
    HasNegativePlane value count ↔ count ≤ Module.finrank ℝ modes := by
  constructor
  · rintro ⟨plane, _, hdim, hplane⟩
    let proj := modes.orthogonalProjectionOnto.toLinearMap.comp (inclusion.toLinearMap.comp plane.subtype)
    have hinjProj : Function.Injective proj := by
      apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
      intro x hx
      by_contra hne
      have hne' : (x : Energy) ≠ 0 := fun hz => hne (Subtype.ext hz)
      have hort := modes.orthogonalProjectionOnto_eq_zero_iff.mp
        (show modes.orthogonalProjectionOnto (inclusion x) = 0 from hx)
      exact (hplane x x.property hne').not_ge (hnonneg x hort)
    rw [← hdim]
    exact LinearMap.finrank_le_finrank_of_injective hinjProj
  · intro hcount
    have hdim : Module.finrank ℝ (Fin count → ℝ) ≤ Module.finrank ℝ modes := by simpa using hcount
    obtain ⟨embed, hembed⟩ := finrank_le_iff_exists_linearMap.mp hdim
    let lifted := solve.toLinearMap.comp (modes.subtype.comp embed)
    have hlinj : Function.Injective lifted := hinj.comp (Subtype.val_injective.comp hembed)
    refine ⟨lifted.range, inferInstance, ?_, ?_⟩
    · simpa using LinearMap.finrank_range_of_inj hlinj
    · rintro _ ⟨x, rfl⟩ hx
      apply hneg (embed x) (embed x).property
      intro hz
      apply hx
      change solve (embed x : Mass) = 0
      rw [hz, map_zero]

end Cartan.Spectral
