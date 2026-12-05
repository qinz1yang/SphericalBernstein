import Mathlib
import Cartan.Lib.SpectralFormIndex

noncomputable section

namespace Cartan.Spectral

variable {Energy Mass : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [NormedAddCommGroup Mass] [InnerProductSpace ℝ Mass]

def shiftedMassForm (inclusion : Energy →L[ℝ] Mass)
    (form : Energy →L[ℝ] Energy →L[ℝ] ℝ) (shift : ℝ) : Energy →L[ℝ] Energy →L[ℝ] ℝ :=
  let pairing : Energy →L[ℝ] Energy →L[ℝ] ℝ := (innerSL ℝ).bilinearComp inclusion inclusion
  form + shift • pairing

@[simp] theorem shiftedMassForm_apply (inclusion : Energy →L[ℝ] Mass)
    (form : Energy →L[ℝ] Energy →L[ℝ] ℝ) (shift : ℝ) (first second : Energy) :
    shiftedMassForm inclusion form shift first second =
      form first second + shift * inner ℝ (inclusion first) (inclusion second) := rfl

theorem exists_coercive_mass_solve [CompleteSpace Energy] [CompleteSpace Mass]
    (inclusion : Energy →L[ℝ] Mass) (form : Energy →L[ℝ] Energy →L[ℝ] ℝ)
    (shift coercivity : ℝ) (hinj : Function.Injective inclusion) (hdense : DenseRange inclusion)
    (hcompact : IsCompactOperator inclusion) (hsym : ∀ x y, form x y = form y x)
    (hpos : 0 < coercivity)
    (hbound : ∀ x, coercivity * ‖x‖ ^ 2 ≤ form x x + shift * ‖inclusion x‖ ^ 2) :
    ∃ solve : Mass →L[ℝ] Energy,
      (∀ load test, shiftedMassForm inclusion form shift (solve load) test =
        inner ℝ load (inclusion test)) ∧ IsCompactOperator (inclusion.comp solve) ∧
      IsSelfAdjoint (inclusion.comp solve) ∧ Function.Injective (inclusion.comp solve) ∧
      ∀ load, 0 ≤ inner ℝ ((inclusion.comp solve) load) load := by
  let shifted := shiftedMassForm inclusion form shift
  have hc : IsCoercive shifted := ⟨coercivity, hpos, fun x => by
    simpa [shifted, real_inner_self_eq_norm_sq, pow_two, mul_assoc] using hbound x⟩
  let equiv := hc.continuousLinearEquivOfBilin
  let solve := equiv.symm.toContinuousLinearMap.comp inclusion.adjoint
  have hsolve (load : Mass) (test : Energy) : shifted (solve load) test =
      inner ℝ load (inclusion test) := by
    rw [← hc.continuousLinearEquivOfBilin_apply]
    change inner ℝ (equiv (equiv.symm (inclusion.adjoint load))) test = _
    rw [equiv.apply_symm_apply, inclusion.adjoint_inner_left]
  have hsymm (x y : Energy) : shifted x y = shifted y x := by
    simp only [shifted, shiftedMassForm_apply, hsym x y, real_inner_comm (inclusion x) (inclusion y)]
  have hadj : Function.Injective inclusion.adjoint := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective inclusion.adjoint.toLinearMap)
    apply LinearMap.ker_eq_bot'.mpr
    intro load hzero
    have hpair (test : Energy) : inner ℝ load (inclusion test) = 0 := by
      rw [← inclusion.adjoint_inner_left, show inclusion.adjoint load = 0 from hzero, inner_zero_left]
    have hself : inner ℝ load load = 0 := hdense.induction_on (p := fun y => inner ℝ load y = 0)
      load (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hpair
    exact inner_self_eq_zero.mp hself
  refine ⟨solve, hsolve, hcompact.comp_clm solve, ?_, hinj.comp (equiv.symm.injective.comp hadj), ?_⟩
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro first second
    change inner ℝ (inclusion (solve first)) second = inner ℝ first (inclusion (solve second))
    rw [real_inner_comm, ← hsolve, ← hsolve, hsymm]
  · intro load
    change 0 ≤ inner ℝ (inclusion (solve load)) load
    rw [real_inner_comm, ← hsolve]
    exact (mul_nonneg hpos.le (sq_nonneg ‖solve load‖)).trans (by
      simpa [shifted, real_inner_self_eq_norm_sq] using hbound (solve load))

end Cartan.Spectral
