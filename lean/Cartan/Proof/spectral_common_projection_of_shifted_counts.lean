import Cartan.Spec.spectral_common_projection_of_shifted_counts
import Cartan.Lib.SpectralRealBelowSpace

namespace Cartan.Proof

open Cartan.Spectral

theorem spectral_common_projection_of_shifted_counts : Cartan.Spec.spectral_common_projection_of_shifted_counts := by
  intro Space _ _ _ op lower upper count selfAdj ordered brackets
  obtain ⟨plane, projInst, preserve, upperNeg, upperNonneg⟩ :=
    exists_below_reducing_space op upper selfAdj
  have comm := preserve op selfAdj (Commute.refl op)
  obtain ⟨finite, rank, lowerNeg⟩ :=
    finite_plane_saturation op ordered.le brackets plane comm upperNeg upperNonneg
  constructor
  · apply Set.disjoint_left.mpr
    intro cut hspec hcut
    exact notMem_spectrum_of_reducing_bounds op hcut.1 hcut.2 plane comm lowerNeg upperNonneg hspec
  · refine ⟨plane.starProjection, ?_, ?_⟩
    · dsimp only
      rw [plane.range_starProjection]
      refine ⟨finite, rank, fun cut hcut => ⟨isStarProjection_starProjection, comm, ?_, ?_⟩⟩
      · intro vec hv hn
        exact (shiftedValue_antitone op hcut.1 vec).trans_lt
          (lowerNeg _ (Submodule.starProjection_eq_self_iff.mp hv) hn)
      · intro vec hv
        exact (upperNonneg _ (plane.starProjection_apply_eq_zero_iff.mp hv)).trans
          (shiftedValue_antitone op hcut.2 vec)
    · rintro other ⟨_, otherRank, allCuts⟩
      obtain ⟨hproj, hcomm, hnegative, _⟩ := allCuts upper ⟨ordered.le, le_rfl⟩
      have hc := preserve other hproj.isSelfAdjoint hcomm
      apply ContinuousLinearMap.IsStarProjection.ext hproj isStarProjection_starProjection
      rw [plane.range_starProjection]
      apply Submodule.eq_of_le_of_finrank_eq _ (otherRank.trans rank.symm)
      rintro vec ⟨origin, horigin⟩
      have fixed : other vec = vec := by
        rw [← horigin]
        exact DFunLike.congr_fun hproj.isIdempotentElem.eq origin
      have fixedTail : other (vec - plane.starProjection vec) = vec - plane.starProjection vec := by
        rw [map_sub, show other (plane.starProjection vec) = plane.starProjection (other vec) from
          DFunLike.congr_fun hc.eq vec, fixed]
      have zeroTail : vec - plane.starProjection vec = 0 := by
        by_contra hn
        exact (hnegative _ fixedTail hn).not_ge (upperNonneg _ (plane.sub_starProjection_mem_orthogonal vec))
      exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp zeroTail).symm

end Cartan.Proof
