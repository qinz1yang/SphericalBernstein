import Cartan.Lib.SpectralFormIndex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

noncomputable section

namespace Cartan.StrictFormBracketKernel

open Spectral Submodule

variable {Space : Type*} [AddCommGroup Space] [Module ℝ Space]

theorem eq_zero_of_strict_bracket (form : LinearMap.BilinForm ℝ Space)
    (symmetric : form.IsSymm) {lower upper : Space → ℝ} {count : ℕ}
    (cap : IndexAtMost lower count) (trial : HasNegativePlane upper count)
    (lower_lt : ∀ vector ≠ 0, lower vector < form vector vector)
    (le_upper : ∀ vector ≠ 0, form vector vector ≤ upper vector)
    {direction : Space} (kernel : ∀ test, form direction test = 0) : direction = 0 := by
  classical
  by_contra nonzero
  obtain ⟨plane, finite, rank, negative⟩ := trial
  let _ := finite
  have negativeForm (vector : Space) (member : vector ∈ plane) (hne : vector ≠ 0) :
      form vector vector < 0 := (le_upper vector hne).trans_lt (negative vector member hne)
  have outside : direction ∉ plane := fun member =>
    (negativeForm direction member nonzero).ne (kernel direction)
  let line := ℝ ∙ direction
  apply cap
  refine ⟨plane ⊔ line, inferInstance, ?_, ?_⟩
  · have dimension := Submodule.finrank_sup_add_finrank_inf_eq plane line
    have disjoint : Disjoint plane line := Submodule.disjoint_span_singleton_of_notMem outside
    rw [disjoint.eq_bot, finrank_bot, add_zero, rank] at dimension
    exact dimension.trans (congrArg (count + ·) (finrank_span_singleton nonzero))
  · intro vector member hne
    apply (lower_lt vector hne).trans_le
    obtain ⟨head, inPlane, tail, inLine, rfl⟩ := Submodule.mem_sup.mp member
    obtain ⟨scale, rfl⟩ := Submodule.mem_span_singleton.mp inLine
    have cross : form head direction = 0 := (symmetric.eq head direction).trans (kernel head)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      kernel, cross, mul_zero, add_zero]
    by_cases zero : head = 0
    · simp [zero]
    · exact (negativeForm head inPlane zero).le

theorem eq_zero_of_energy_error (form : LinearMap.BilinForm ℝ Space) (symmetric : form.IsSymm)
    (dirichlet potential : Space → ℝ) {count : ℕ}
    (cap : IndexAtMost (fun vector => dirichlet vector - (65 / 63) * potential vector) count)
    (trial : HasNegativePlane (fun vector => dirichlet vector - (63 / 65) * potential vector) count)
    (error : ∀ vector ≠ 0, |form vector vector - (dirichlet vector - potential vector)| <
      (dirichlet vector + potential vector) / 64)
    {direction : Space} (kernel : ∀ test, form direction test = 0) : direction = 0 := by
  let lower := fun vector => (63 / 64 : ℝ) * (dirichlet vector - (65 / 63) * potential vector)
  let upper := fun vector => (65 / 64 : ℝ) * (dirichlet vector - (63 / 65) * potential vector)
  apply eq_zero_of_strict_bracket form symmetric (lower := lower) (upper := upper)
      (count := count) _ _ _ _ kernel
  · rintro ⟨plane, finite, rank, neg⟩
    apply cap
    refine ⟨plane, finite, rank, fun vector member hne => ?_⟩
    exact neg_of_mul_neg_right (neg vector member hne) (by norm_num : (0 : ℝ) ≤ 63 / 64)
  · obtain ⟨plane, finite, rank, neg⟩ := trial
    exact ⟨plane, finite, rank, fun vector member hne =>
      mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 65 / 64) (neg vector member hne)⟩
  · intro vector hne
    dsimp only [lower]
    linarith only [(abs_lt.mp (error vector hne)).1]
  · intro vector hne
    dsimp only [upper]
    linarith only [(abs_lt.mp (error vector hne)).2]

end Cartan.StrictFormBracketKernel
