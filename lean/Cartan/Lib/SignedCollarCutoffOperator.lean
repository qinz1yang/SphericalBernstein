import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.PhysicalHolderLocalization

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SignedCollarCutoffOperator

open SignedNormalHolderChart FoldedGateNormalChart PhysicalHolderJetBounds PhysicalHolderAmbient

variable {dim order : ℕ} {surface : Set (Sphere (dim + 5))} (collar : Collar dim surface)

private def extensionLinear (degree : order ≤ 2) : Ambient dim order →ₗ[ℝ] Ambient dim order where
  toFun field := ⟨fun point => collar.cutoff point * valueMap field (collar.foot point), by
    obtain ⟨bound, estimate⟩ := PhysicalHolderLocalization.cutoff_comp_jetBound degree
      (jetBound_norm field) (collar.footSmooth.of_le (by simp [Round.smoothOrder]))
      collar.cutoffSmooth collar.compactCutoff
    obtain ⟨other, same, _⟩ := ambient_of_jetBound estimate
    rw [← same]
    exact other.property⟩
  map_add' left right := contDiffHolderSpace_ext fun point => mul_add _ _ _
  map_smul' scalar field := contDiffHolderSpace_ext fun point => mul_left_comm _ _ _

def extension (degree : order ≤ 2) : Ambient dim order →L[ℝ] Ambient dim order :=
  ContinuousLinearMap.ofSeqClosedGraph (g := extensionLinear collar degree) (by
    intro sequence field limit converges extended
    apply contDiffHolderSpace_ext
    intro point
    apply tendsto_nhds_unique ((evaluation point).continuous.continuousAt.tendsto.comp extended)
    exact ((evaluation (collar.foot point)).continuous.continuousAt.tendsto.comp converges).const_mul
      (collar.cutoff point))

theorem extension_apply (degree : order ≤ 2) (field : Ambient dim order) (point : Vec (dim + 6)) :
    valueMap (extension collar degree field) point = collar.cutoff point * valueMap field (collar.foot point) := rfl

theorem extension_trace (degree : order ≤ 2) (field : Ambient dim order) :
    EqOn (valueMap (extension collar degree field)) (valueMap field) (Round.inSpace surface) := by
  intro point member
  rw [extension_apply, (collar.fixes point member).1, (collar.fixes point member).2, one_mul]

theorem extension_section (degree : order ≤ 2) (field : Ambient dim order)
    (invar : invariant surface) (reflected : sigma '' surface = surface)
    (signed : SignedOn dim surface (valueMap field)) : extension collar degree field ∈ collar.sections order := by
  have trace := extension_trace collar degree field
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro rot orth point member
    have maps : MapsTo (act rot orth) (Round.inSpace surface) (Round.inSpace surface) :=
      mapsTo_iff_image_subset.mpr (invar rot orth).le
    exact (trace (maps member)).trans ((signed.1 rot orth point member).trans (trace member).symm)
  · intro point member
    have maps : MapsTo (reflection dim) (Round.inSpace surface) (Round.inSpace surface) := by
      rintro _ ⟨base, belongs, rfl⟩
      exact ⟨sigma base, reflected ▸ mem_image_of_mem sigma belongs, rfl⟩
    exact (trace (maps member)).trans ((signed.2 point member).trans (congrArg Neg.neg (trace member).symm))
  · intro point
    rw [extension_apply]
    by_cases zero : collar.cutoff point = 0
    · simp [zero]
    · rw [trace (collar.maps (collar.inside (subset_tsupport _ zero)))]

end Cartan.SignedCollarCutoffOperator
