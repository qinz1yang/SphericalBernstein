import Cartan.Spec.round_signed_third_jet_holder_lift
import Cartan.Lib.CutoffPullbackJetEstimate
import Cartan.Lib.SchauderJetConvexBounds

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open FoldedGateNormalChart PhysicalHolderJetBounds PhysicalDistanceSchauder

theorem round_signed_third_jet_holder_lift : Cartan.Spec.round_signed_third_jet_holder_lift := by
  intro dim surface invariantSurface reflectedSurface collar cap capPos
  have cutSmooth : ContDiff ℝ (3 : ℕ) collar.cutoff := collar.cutoffSmooth.of_le (by simp [Round.smoothOrder])
  have footSmooth : ContDiff ℝ (3 : ℕ) collar.foot := collar.footSmooth.of_le (by simp [Round.smoothOrder])
  obtain ⟨factor, factorPos, estimate⟩ :=
    CutoffPullbackJetEstimate.exists_bound cutSmooth collar.compactCutoff footSmooth
  let radius := cap / (16 * factor)
  have radiusPos : 0 < radius := div_pos capPos (by positivity)
  have budget : (16 * factor) * radius = cap := by
    dsimp [radius]
    field_simp
  refine ⟨radius, radiusPos, ?_⟩
  intro offset smooth signed small
  have offsetSmooth : ContDiff ℝ (3 : ℕ) offset := smooth.of_le (by simp [Round.smoothOrder])
  let extension := fun point => collar.cutoff point * offset (collar.foot point)
  have regular : ContDiff ℝ (3 : ℕ) extension := cutSmooth.mul (offsetSmooth.comp footSmooth)
  have globalBound := estimate offsetSmooth radiusPos.le (fun degree allowed point member =>
    (small degree allowed _ (collar.maps (collar.inside member))).le)
  have jets : jetBound dim 2 (2 * (factor * radius)) extension :=
    SchauderJetConvexBounds.holder_below_order (order := 3) isOpen_univ convex_univ
      (by norm_num) (by norm_num) (mul_nonneg factorPos.le radiusPos.le) regular.contDiffOn
      (fun degree allowed point _ => globalBound degree allowed point) (by decide)
  obtain ⟨value, valueEq, normBound⟩ := ambient_of_jetBound jets
  have trace : EqOn extension offset (Round.inSpace surface) := by
    intro point member
    simp [extension, (collar.fixes point member).1, (collar.fixes point member).2]
  have sectionMem : value ∈ collar.sections 2 := by
    change SignedOn dim surface (valueMap value) ∧
      ∀ point, valueMap value point = collar.cutoff point * valueMap value (collar.foot point)
    rw [valueEq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro rotation orthogonal point member
      have rotated : act rotation orthogonal point ∈ Round.inSpace surface :=
        (invariantSurface rotation orthogonal).subset ⟨point, member, rfl⟩
      rw [trace rotated, trace member]
      exact signed.1 rotation orthogonal point member
    · intro point member
      have reflected : reflection dim point ∈ Round.inSpace surface := by
        obtain ⟨source, sourceMem, rfl⟩ := member
        exact ⟨sigma source, reflectedSurface.subset ⟨source, sourceMem, rfl⟩, rfl⟩
      rw [trace reflected, trace member]
      exact signed.2 point member
    · intro point
      by_cases member : point ∈ tsupport collar.cutoff
      · change collar.cutoff point * offset (collar.foot point) = _
        rw [trace (collar.maps (collar.inside member))]
      · have vanish : collar.cutoff point = 0 := by
          by_contra nonzero
          exact member (subset_closure nonzero)
        simp [extension, vanish]
  refine ⟨⟨value, sectionMem⟩, ?_, ?_⟩
  · change ‖value‖ < cap
    apply normBound.trans_lt
    calc
      _ = (8 * factor) * radius := by norm_num <;> ring
      _ < (16 * factor) * radius := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by norm_num) factorPos) radiusPos
      _ = cap := budget
  · change EqOn offset (valueMap value) _
    rw [valueEq]
    exact trace.symm

end Cartan.Proof
