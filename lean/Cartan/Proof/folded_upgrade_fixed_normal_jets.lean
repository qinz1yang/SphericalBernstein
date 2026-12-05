import Cartan.Spec.folded_upgrade_fixed_normal_jets
import Cartan.Lib.RoundConnectedNormalSign

open Set Filter Topology

namespace Cartan.Proof

theorem folded_upgrade_fixed_normal_jets : Cartan.Spec.folded_upgrade_fixed_normal_jets := by
  classical
  intro dim gate upgrade point normal surface closed connected unit order radius positive
  by_contra failure
  obtain ⟨sequence, tends, exceptions⟩ := exists_seq_forall_of_frequently (not_eventually.mp failure)
  obtain ⟨subseq, other, offset, _, otherUnit, smooth, images, small⟩ := upgrade sequence point tends
  have jets : ∀ᶠ index : ℕ in atTop,
      FoldedGateNormalChart.SmallJet dim surface order radius (offset index) := by
    apply (eventually_all_finite (Set.finite_Iic order)).2
    intro degree _
    exact small degree radius positive
  obtain ⟨index, image, bounds⟩ := (images.and jets).exists
  apply exceptions (subseq index)
  rcases RoundConnectedNormalSign.unit_eq_or_neg_on closed.2.2 connected.isPreconnected unit otherUnit
      with same | opposite
  · refine ⟨offset index, smooth index, bounds, image.trans ?_⟩
    unfold Round.graph
    apply congrArg (Set.preimage Subtype.val)
    apply Set.image_congr
    intro foot member
    rw [same member]
  · refine ⟨-(offset index), (smooth index).neg, ?_, image.trans ?_⟩
    · intro degree allowed foot member
      simpa only [iteratedFDeriv_neg_apply, norm_neg] using bounds degree allowed foot member
    · unfold Round.graph
      apply congrArg (Set.preimage Subtype.val)
      apply Set.image_congr
      intro foot member
      simp [Round.normalPoint, opposite member]

end Cartan.Proof
