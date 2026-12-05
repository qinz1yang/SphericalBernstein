import Cartan.Lib.CylinderNodalInertia
import Cartan.Proof.spectral_common_projection_of_shifted_counts
import Cartan.Proof.spectral_gap_inverse_and_projection_stability

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedFiniteTestGap

open Spectral

theorem finite_test_witness {Space : Type} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]
    (form : LinearMap.BilinForm ℝ Space) (symmetry : ∀ first second, form first second = form second first)
    {gap : ℝ} (positive : 0 < gap) {count : ℕ} (brackets : BracketsIndex count
      (fun test => form test test - gap * ‖test‖ ^ 2) (fun test => form test test + gap * ‖test‖ ^ 2)) (value : Space) :
    ∃ test : Space, ‖test‖ ≤ 1 ∧ gap * ‖value‖ ≤ |form value test| := by
  classical
  obtain ⟨lower, trial, finite, dim, negative⟩ := brackets
  letI : FiniteDimensional ℝ trial := finite
  let window := trial ⊔ Submodule.span ℝ {value}
  have trialLe : trial ≤ window := le_sup_left
  have valueMem : value ∈ window := (le_sup_right : Submodule.span ℝ {value} ≤ window) (Submodule.subset_span (mem_singleton value))
  let vector : window := ⟨value,valueMem⟩
  haveI : FiniteDimensional ℝ window := by dsimp only [window]; infer_instance
  haveI : CompleteSpace window := FiniteDimensional.complete ℝ window
  let bilin := (form.restrict window).toContinuousBilinearMap
  let op := InnerProductSpace.continuousLinearMapOfBilin bilin
  have law (first second : window) : inner ℝ (op first) second = form first.val second.val :=
    InnerProductSpace.continuousLinearMapOfBilin_apply bilin first second
  have adj : IsSelfAdjoint op := by
    apply LinearMap.IsSymmetric.isSelfAdjoint
    intro x y
    change inner ℝ (op x) y = inner ℝ x (op y)
    rw [law, real_inner_comm, law, symmetry]
  have shiftedUpper (x : window) : shiftedValue op (-gap) x = form x.val x.val + gap * ‖x.val‖ ^ 2 := by
    rw [shiftedValue, law, Submodule.norm_coe]; ring
  have restricted : BracketsIndex count (shiftedValue op gap) (shiftedValue op (-gap)) := by
    constructor
    · intro bad
      exact lower (CylinderNodalInertia.map_plane window.subtype (by simp) (fun x => le_of_eq (by
        change form x.val x.val - gap * ‖x‖ ^ 2 = inner ℝ (op x) x - gap * ‖x‖ ^ 2
        rw [law])) bad)
    · let embed : trial →ₗ[ℝ] window := Submodule.inclusion trialLe
      refine ⟨LinearMap.range embed, inferInstance, (LinearMap.finrank_range_of_inj (Submodule.inclusion_injective trialLe)).trans dim, ?_⟩
      rintro _ ⟨x,rfl⟩ ne
      rw [shiftedUpper]
      exact negative x.val x.property fun zero => ne (Subtype.ext zero)
  have away := (Proof.spectral_common_projection_of_shifted_counts window op (-gap) gap count adj (by linarith) restricted).1.mono_right Ioo_subset_Ico_self
  obtain ⟨inverse, leftInv, _, maxNorm⟩ := (Proof.spectral_gap_inverse_and_projection_stability window op op gap adj adj positive away (by simpa using positive)).2.1
  have invBound : ‖inverse‖ ≤ 1 / gap := by simpa using maxNorm
  have inverted : inverse (op vector) = vector := by change (inverse * op) vector = vector; rw [leftInv]; rfl
  have recover : ‖vector‖ ≤ (1/gap) * ‖op vector‖ := calc
    _ = ‖inverse (op vector)‖ := congrArg norm inverted.symm
    _ ≤ _ := inverse.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right invBound (norm_nonneg _)
  let test : window := ‖op vector‖⁻¹ • op vector
  have testNorm : ‖test‖ ≤ 1 := by
    by_cases zero : op vector = 0
    · simp [test,zero]
    · exact (norm_smul_inv_norm (𝕜 := ℝ) zero).le
  refine ⟨test.val, testNorm, ?_⟩
  have pairing : |form value test.val| = ‖op vector‖ := by
    change |form vector.val test.val| = _
    rw [← law, show inner ℝ (op vector) test = ‖op vector‖⁻¹ * ‖op vector‖ ^ 2 by
      dsimp only [test]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]]
    by_cases zero : ‖op vector‖ = 0
    · simp [zero]
    · rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _))]; field_simp
  rw [pairing]
  calc
    _ ≤ gap * ((1 / gap) * ‖op vector‖) := mul_le_mul_of_nonneg_left recover positive.le
    _ = _ := by field_simp

theorem mapped_test_witness {Test Space : Type} [AddCommGroup Test] [Module ℝ Test] [NormedAddCommGroup Space]
    [InnerProductSpace ℝ Space] (lift : Test →ₗ[ℝ] Space) (injective : Function.Injective lift)
    (form : LinearMap.BilinForm ℝ Test) (symmetry : ∀ first second, form first second = form second first)
    {gap : ℝ} (positive : 0 < gap) {count : ℕ} (brackets : BracketsIndex count
      (fun test => form test test - gap * ‖lift test‖ ^ 2) (fun test => form test test + gap * ‖lift test‖ ^ 2)) (value : Test) :
    ∃ test : Test, ‖lift test‖ ≤ 1 ∧ gap * ‖lift value‖ ≤ |form value test| := by
  letI : NormedAddCommGroup Test := NormedAddCommGroup.induced Test Space lift injective
  letI : InnerProductSpace ℝ Test := InnerProductSpace.induced lift
  exact finite_test_witness form symmetry positive brackets value

end Cartan.FoldedFiniteTestGap
