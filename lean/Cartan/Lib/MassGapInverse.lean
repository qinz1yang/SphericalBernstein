import Mathlib
import Cartan.Lib.CompactMassCuts
import Cartan.Lib.CoerciveMassSolve

noncomputable section

namespace Cartan.Spectral

open Module.End
open scoped InnerProductSpace

variable {Energy Mass : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [NormedAddCommGroup Mass] [InnerProductSpace ℝ Mass]

theorem mass_gap_of_equal_cuts {resolvent : Mass →L[ℝ] Mass} (hsym : resolvent.IsSymmetric)
    {shift gap : ℝ} (heq : massModesBelow resolvent shift (-gap) = massModesBelow resolvent shift gap)
    {value : ℝ} (hpos : 0 < value) (heigen : HasEigenvalue resolvent.toLinearMap value) :
    gap ≤ |value⁻¹ - shift| := by
  by_contra! hsmall
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hsmall
  obtain ⟨vector, hvec, hne⟩ := heigen.exists_hasEigenvector
  have hhigh := eigenspace_le_massModesBelow hpos hhi hvec
  rw [← heq] at hhigh
  have hlow := eigenspace_le_massModesBelow_orthogonal hsym hlo.not_gt hvec
  exact hne (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hlow vector hhigh))

theorem exists_mass_inverse_of_gap_estimate [CompleteSpace Mass] (inclusion : Energy →L[ℝ] Mass)
    (form : Energy →L[ℝ] Energy →L[ℝ] ℝ) (solve : Mass →L[ℝ] Energy) (shift gap : ℝ)
    (hweak : ∀ load test, shiftedMassForm inclusion form shift (solve load) test =
      inner ℝ load (inclusion test)) (hcompact : IsCompactOperator (inclusion.comp solve))
    (hgap : 0 < gap) (hbound : ∀ vector, gap * ‖(inclusion.comp solve) vector‖ ≤
      ‖vector - shift • (inclusion.comp solve) vector‖) :
    ∃ inverse : Mass →L[ℝ] Mass, IsWeakMassResolvent inclusion form 0 inverse ∧
      IsCompactOperator inverse ∧ ‖inverse‖ ≤ 1 / gap := by
  let resolvent := inclusion.comp solve
  let affine : Mass →L[ℝ] Mass := 1 - shift • resolvent
  have hzero (x : Mass) (hz : x - shift • resolvent x = 0) : x = 0 := by
    have h := hbound x
    change gap * ‖resolvent x‖ ≤ ‖x - shift • resolvent x‖ at h
    rw [hz, norm_zero] at h
    have hr : resolvent x = 0 := by
      by_contra hn
      exact h.not_gt (mul_pos hgap (norm_pos_iff.mpr hn))
    simpa [hr] using hz
  have hc : IsCompactOperator (shift • resolvent : Mass →L[ℝ] Mass) := hcompact.smul shift
  have hno : ¬ HasEigenvalue (shift • resolvent : Mass →L[ℝ] Mass).toLinearMap 1 := by
    intro he
    obtain ⟨x, hx, hn⟩ := he.exists_hasEigenvector
    have hx' : shift • resolvent x = x := by simpa using mem_eigenspace_iff.mp hx
    exact hn (hzero x (sub_eq_zero.mpr hx'.symm))
  have hunit : IsUnit affine := by
    have hr := (hc.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero).resolve_left hno
    simpa [affine, spectrum.mem_resolventSet_iff] using hr
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let equiv := ContinuousLinearEquiv.ofBijective affine (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  let undo := equiv.symm.toContinuousLinearMap
  have hundo (load : Mass) : undo load - shift • resolvent (undo load) = load :=
    equiv.apply_symm_apply load
  refine ⟨resolvent.comp undo, ⟨solve.comp undo, rfl, ?_⟩, hcompact.comp_clm undo, ?_⟩
  · intro load test
    have heq := congrArg (fun x => inner ℝ x (inclusion test)) (hundo load)
    simp only [inner_sub_left, real_inner_smul_left] at heq
    have hw := hweak (undo load) test
    simp only [shiftedMassForm_apply] at hw
    change form (solve (undo load)) test - 0 * _ = _
    change inner ℝ (undo load) (inclusion test) - shift *
      inner ℝ (inclusion (solve (undo load))) (inclusion test) = _ at heq
    linarith
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro load
    have h := hbound (undo load)
    change gap * ‖resolvent (undo load)‖ ≤ ‖undo load - shift • resolvent (undo load)‖ at h
    rw [hundo] at h
    calc
      ‖resolvent (undo load)‖ ≤ ‖load‖ / gap := (le_div_iff₀ hgap).mpr (by linarith)
      _ = (1 / gap) * ‖load‖ := by ring

end Cartan.Spectral
