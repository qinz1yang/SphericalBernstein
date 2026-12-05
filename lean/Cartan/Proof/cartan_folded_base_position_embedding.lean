import Cartan.Spec.cartan_folded_base_position_embedding
import Cartan.Proof.round_codimension_one_full_rank_embedding
import Cartan.Lib.PhysicalBasePositionRecovery
import Cartan.Lib.SphereRankFromAmbientRecovery

open Manifold
open scoped Manifold ContDiff

namespace Cartan.Proof

theorem cartan_folded_base_position_embedding : Cartan.Spec.cartan_folded_base_position_embedding := by
  intro coverage dim center allowed bounds base samples smooth injective
  have positive : 0 < dim := by rcases allowed with rfl | rfl <;> decide
  have recovery (foot : Sphere (dim + 4)) :
      PhysicalBasePositionRecovery.recover center (base foot).val = foot.val ∧
      ContDiffAt ℝ ∞ (PhysicalBasePositionRecovery.recover center) (base foot).val := by
    obtain ⟨beta, betaMem, label, labelMem, rotation, axis, unit, presented⟩ := coverage dim positive foot
    have image := samples beta betaMem label labelMem rotation axis unit foot presented
    change (base foot).val = _ at image
    rw [image, presented]
    exact ⟨PhysicalBasePositionRecovery.recover_sample bounds rotation unit beta label,
      PhysicalBasePositionRecovery.recover_smooth bounds rotation unit beta label⟩
  apply round_codimension_one_full_rank_embedding (dim + 4) base injective
  intro foot
  exact ⟨smooth foot, SphereRankFromAmbientRecovery.injective_mfderiv (fun point => (recovery point).1)
    foot (smooth foot) (recovery foot).2⟩

end Cartan.Proof
