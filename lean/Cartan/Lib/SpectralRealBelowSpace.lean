import Cartan.Lib.SpectralRealSignFactors
import Cartan.Lib.SpectralReducingGap

noncomputable section

namespace Cartan.Spectral

variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space] [CompleteSpace Space]

theorem exists_below_reducing_space (op : Space →L[ℝ] Space) (cut : ℝ) (hs : IsSelfAdjoint op) :
    ∃ (plane : Submodule ℝ Space) (_ : plane.HasOrthogonalProjection),
      (∀ other : Space →L[ℝ] Space, IsSelfAdjoint other → Commute op other →
        Commute other plane.starProjection) ∧
      (∀ vec ∈ plane, vec ≠ 0 → shiftedValue op cut vec < 0) ∧
      ∀ vec ∈ planeᗮ, 0 ≤ shiftedValue op cut vec := by
  let shift := op - algebraMap ℝ (Space →L[ℝ] Space) cut
  have hshift : IsSelfAdjoint shift := hs.sub (by
    rw [Algebra.algebraMap_eq_smul_one]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all cut) (.one _))
  obtain ⟨pos, neg, hpos, hneg, hpz, heq, hcomm⟩ := exists_real_sign_factors shift hshift
  let kernel := neg.toLinearMap.ker
  letI : IsClosed (kernel : Set Space) := neg.isClosed_ker
  let plane := kernelᗮ
  have horth : planeᗮ = kernel := kernel.orthogonal_orthogonal
  have values (vec : Space) : shiftedValue op cut vec = ‖pos vec‖ ^ 2 - ‖neg vec‖ ^ 2 := by
    rw [← inner_shifted_operator]
    change inner ℝ (shift vec) vec = _
    rw [← heq]
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, pow_two, ContinuousLinearMap.mul_apply]
    rw [hpos.isSymmetric.apply_clm, hneg.isSymmetric.apply_clm, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    simp only [pow_two]
  have hnp : neg * pos = 0 := by
    simpa only [star_mul, hpos.star_eq, hneg.star_eq, star_zero] using congrArg star hpz
  have intoKernel (vec : Space) : pos vec ∈ kernel := DFunLike.congr_fun hnp vec
  refine ⟨plane, inferInstance, ?_, ?_, ?_⟩
  · intro other ho commute
    have hn := hcomm other (commute.sub_left (Algebra.commute_algebraMap_left _ _))
    have preserve : ∀ vec ∈ kernel, other vec ∈ kernel := by
      intro vec hv
      change neg vec = 0 at hv
      change neg (other vec) = 0
      rw [show neg (other vec) = other (neg vec) from DFunLike.congr_fun hn.eq vec, hv, map_zero]
    apply Commute.symm
    apply (ContinuousLinearMap.IsIdempotentElem.commute_iff plane.isIdempotentElem_starProjection).mpr
    rw [plane.range_starProjection, plane.ker_starProjection, horth,
      Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
      Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    refine ⟨?_, preserve⟩
    intro vec hv
    apply (Submodule.mem_orthogonal kernel _).mpr
    intro arg ha
    change inner ℝ arg (other vec) = 0
    rw [← ho.isSymmetric.apply_clm]
    exact (Submodule.mem_orthogonal kernel _).mp hv _ (preserve _ ha)
  · intro vec hv hn
    have hzero : pos vec = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [hpos.isSymmetric.apply_clm]
      exact (Submodule.mem_orthogonal' kernel _).mp hv _ (intoKernel _)
    have hne : neg vec ≠ 0 := fun he => hn <| (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((Submodule.mem_orthogonal kernel _).mp hv _ he)
    rw [values, hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))
  · intro vec hv
    rw [horth] at hv
    change neg vec = 0 at hv
    simp only [values, hv, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, sq_nonneg]

end Cartan.Spectral
