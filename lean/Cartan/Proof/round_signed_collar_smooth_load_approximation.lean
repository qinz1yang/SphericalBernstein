import Cartan.Spec.round_signed_collar_smooth_load_approximation
import Cartan.Lib.SignedCollarCutoffOperator
import Cartan.Lib.SignedOrbitHolderAverage
import Cartan.Lib.AmbientHolderLoadMollification

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open PhysicalHolderJetBounds PhysicalPolarTestAverage SignedCollarCutoffOperator

theorem round_signed_collar_smooth_load_approximation : Cartan.Spec.round_signed_collar_smooth_load_approximation := by
  intro dim surface invar reflected collar load
  obtain ⟨family, regular, bounded, oscillation, converges⟩ := AmbientHolderLoadMollification.smooth_family load.val
  let ambient (index : ℕ) : Ambient dim 0 := HolderFieldCalculus.pack (field := projected (family index))
    (norm_nonneg load.val) (SignedOrbitHolderAverage.norm_le (bounded index))
    (SignedOrbitHolderAverage.oscillation_le (regular index).continuous (oscillation index))
  let degree : 0 ≤ 2 := by decide
  let loads (index : ℕ) : collar.sections 0 := ⟨extension collar degree (ambient index),
    extension_section collar degree (ambient index) invar reflected (SignedOrbitHolderAverage.signed surface (family index))⟩
  refine ⟨loads, ‖extension collar degree‖ * (2 * ‖load.val‖), ?_, ?_, ?_⟩
  · intro index
    change ContDiff ℝ ∞ (fun point => collar.cutoff point * projected (family index) (collar.foot point))
    exact collar.cutoffSmooth.mul ((SignedOrbitHolderAverage.smooth (regular index)).comp collar.footSmooth)
  · intro index
    have bound : ‖ambient index‖ ≤ 2 * ‖load.val‖ := HolderFieldCalculus.norm_pack_le _ _ _
    exact ((extension collar degree).le_opNorm (ambient index)).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  · intro point member
    have trace : (fun index => collar.rep (loads index) point) = (fun index => projected (family index) point) :=
      funext fun index => extension_trace collar degree (ambient index) member
    have fixed : projected (valueMap load.val) point = collar.rep load point :=
      SignedOrbitHolderAverage.agrees invar load.property.1 member
    rw [trace, ← fixed]
    exact SignedOrbitHolderAverage.tendsto_projected (fun index => (regular index).continuous) bounded converges point

end Cartan.Proof
