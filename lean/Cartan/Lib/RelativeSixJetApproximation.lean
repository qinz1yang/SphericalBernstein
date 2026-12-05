import Mathlib

namespace Cartan.RelativeSixJetApproximation

open scoped ContDiff

def Approximable (left right : ℝ) (original : ℝ → ℝ) : Prop :=
  ContDiff ℝ 6 original ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ smooth : ℝ → ℝ,
    ContDiff ℝ ∞ smooth ∧ (∀ x, x ≤ left ∨ right ≤ x → smooth x = original x) ∧
    ∀ order : ℕ, order ≤ 6 → ∀ x : ℝ,
      |iteratedDeriv order smooth x - iteratedDeriv order original x| < tolerance

variable {left right : ℝ} {first second : ℝ → ℝ}

theorem of_smooth (hf : ContDiff ℝ ∞ first) : Approximable left right first := by
  refine ⟨hf.of_le (by simp), fun tolerance ht => ⟨first, hf, fun _ _ => rfl, ?_⟩⟩
  intro order ho x
  simpa using ht

private theorem lower_order {order : ℕ} (ho : order ≤ 6) : (order : WithTop ℕ∞) ≤ 6 := by
  exact_mod_cast ho

theorem add (hf : Approximable left right first) (hg : Approximable left right second) :
    Approximable left right (fun x => first x + second x) := by
  refine ⟨hf.1.add hg.1, fun tolerance ht => ?_⟩
  obtain ⟨smoothF, hF, hFe, hFb⟩ := hf.2 _ (half_pos ht)
  obtain ⟨smoothG, hG, hGe, hGb⟩ := hg.2 _ (half_pos ht)
  refine ⟨fun x => smoothF x + smoothG x, hF.add hG,
    fun x hx => congrArg₂ (· + ·) (hFe x hx) (hGe x hx), ?_⟩
  intro order ho x
  rw [iteratedDeriv_fun_add (hF.of_le (by simp)).contDiffAt (hG.of_le (by simp)).contDiffAt,
    iteratedDeriv_fun_add (hf.1.of_le (lower_order ho)).contDiffAt
      (hg.1.of_le (lower_order ho)).contDiffAt]
  rw [show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
  exact (abs_add_le _ _).trans_lt (by linarith [hFb order ho x, hGb order ho x])

theorem const_mul (coeff : ℝ) (hf : Approximable left right first) :
    Approximable left right (fun x => coeff * first x) := by
  refine ⟨contDiff_const.mul hf.1, fun tolerance ht => ?_⟩
  have hp : 0 < |coeff| + 1 := by positivity
  obtain ⟨smooth, hs, he, hb⟩ := hf.2 _ (div_pos ht hp)
  refine ⟨fun x => coeff * smooth x, contDiff_const.mul hs,
    fun x hx => congrArg (coeff * ·) (he x hx), ?_⟩
  intro order ho x
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ← mul_sub, abs_mul]
  have h := (lt_div_iff₀ hp).mp (hb order ho x)
  nlinarith [abs_nonneg (iteratedDeriv order smooth x - iteratedDeriv order first x)]

theorem sum {ι : Type*} (indices : Finset ι) (terms : ι → ℝ → ℝ)
    (h : ∀ index ∈ indices, Approximable left right (terms index)) :
    Approximable left right (fun x => ∑ index ∈ indices, terms index x) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using (of_smooth (left := left) (right := right)
      (contDiff_const (c := (0 : ℝ))))
  | @insert index indices hi ih =>
    simpa [Finset.sum_insert, hi] using add (h index (by simp))
      (ih fun term hterm => h term (by simp [hterm]))

end Cartan.RelativeSixJetApproximation
