import Cartan.Spec.round_weak_mean_zero_iff_minimal
import Cartan.Lib.SphericalMeanOnOverlaps
import Cartan.Lib.HausdorffPatchNeighborhoods
import Cartan.Lib.AmbientMeanFieldTesting

open Set MeasureTheory Cartan.Round Cartan.SphericalPatchMeanPairings
open scoped InnerProductSpace ContDiff Topology

namespace Cartan.Proof

theorem round_weak_mean_zero_iff_minimal : Cartan.Spec.round_weak_mean_zero_iff_minimal := by
  intro formula k surface closed
  let carrier := inSpace surface
  let curvature := fun point => patchSphericalMeanVector (patchAt (k + 4) carrier point)
  have reg : Regular (k + 4) carrier := closed.2.2
  have compact : IsCompact carrier := closed.2.1.image continuous_subtype_val
  have unit : ∀ point ∈ carrier, ‖point‖ = 1 := by
    rintro _ ⟨point, _, rfl⟩
    exact mem_sphere_zero_iff_norm.mp point.property
  constructor
  · intro weak
    have zero : ∀ point ∈ carrier, curvature point = 0 := by
      refine AmbientMeanFieldTesting.zero_of_smooth_pairings compact
        (HausdorffPatchNeighborhoods.compact_mass_lt_top formula compact reg) ?_
        (SphericalMeanOnOverlaps.continuous_chosen_mean unit reg) ?_
      · intro point inside region near
        exact (HausdorffPatchNeighborhoods.local_mass formula (chosen_at reg inside)).2 region near
      · intro field smooth
        exact (AmbientMeanFieldTesting.sphere_setIntegral_inSpace surface ((k : ℝ) + 4) (by positivity)
          (fun coord => ⟪field coord, curvature coord⟫_ℝ)).trans (weak field smooth)
    intro point patch atPatch normal hn
    have inside := at_mem atPatch
    have agree := SphericalMeanOnOverlaps.mean_agrees unit atPatch (chosen_at reg inside)
    rw [← mean_pairing hn, agree.trans (zero point inside)]
    simp
  · intro minimal field _
    calc
      _ = ∫ _ in surface, (0 : ℝ) ∂μH[(k : ℝ) + 4] := by
        apply setIntegral_congr_fun closed.2.1.isClosed.measurableSet
        intro point inside
        have mem : point.val ∈ carrier := ⟨point, inside, rfl⟩
        change ⟪field point.val, patchSphericalMeanVector (patchAt (k + 4) carrier point.val)⟫_ℝ = 0
        rw [patch_mean_zero_of_minimal unit minimal (chosen_at reg mem)]
        simp
      _ = 0 := by simp

end Cartan.Proof
