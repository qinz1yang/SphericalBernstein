import Cartan.Lib.RoundReflectionNormalSign
import Cartan.Lib.RoundIsometricPatchTrace

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.ConnectedPatchNormalSigns

open Round

theorem constant_choice {Base : Type*} [TopologicalSpace Base] {amb : ℕ} {domain : Set Base}
    (connected : IsPreconnected domain) {left right : Base → Space amb}
    (leftCont : ContinuousOn left domain) (rightCont : ContinuousOn right domain)
    (unit : ∀ point ∈ domain, ‖right point‖ = 1)
    (options : ∀ point ∈ domain, left point = right point ∨ left point = -right point) :
    EqOn left right domain ∨ EqOn left (-right) domain := by
  let : PreconnectedSpace domain := isPreconnected_iff_preconnectedSpace.mp connected
  let positive := {point : domain | left point = right point}
  let negative := {point : domain | left point = -right point}
  have closed : IsClosed positive := isClosed_eq leftCont.domRestrict rightCont.domRestrict
  have closedNeg : IsClosed negative := isClosed_eq leftCont.domRestrict rightCont.domRestrict.neg
  have complement : positive = negativeᶜ := by
    ext point
    change (left point = right point) ↔ ¬left point = -right point
    refine ⟨fun same opposite => ?_, (options point point.property).resolve_right⟩
    have diff : right point - (-right point) = 0 := sub_eq_zero.mpr (same.symm.trans opposite)
    have vanish := congrArg norm diff
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, unit _ point.property, norm_zero] at vanish
    norm_num at vanish
  by_cases inhabited : positive.Nonempty
  · have clopen : IsClopen positive := ⟨closed, complement ▸ closedNeg.isOpen_compl⟩
    exact Or.inl fun point member => eq_univ_iff_forall.mp (clopen.eq_univ inhabited) ⟨point,member⟩
  · exact Or.inr fun point member => (options point member).resolve_left fun same => inhabited ⟨⟨point,member⟩,same⟩

theorem transport_options {dim : ℕ} {surface : Set (Sphere (dim+1))} {normal : Space (dim+2) → Space (dim+2)}
    (regular : Regular dim (inSpace surface)) (unit : UnitNormal dim (inSpace surface) normal)
    (motion : Space (dim+2) ≃ₗᵢ[ℝ] Space (dim+2)) (preserves : motion '' inSpace surface = inSpace surface)
    {point : Space (dim+2)} (member : point ∈ inSpace surface) :
    normal (motion point) = motion (normal point) ∨ normal (motion point) = -motion (normal point) := by
  obtain ⟨patch, here⟩ := regular _ member
  have there := RoundIsometricPatchTrace.at_image motion here
  rw [preserves] at there
  exact RoundPatchNormalLine.unit_unique (fun _ hit => RoundVar.norm_of_mem_inSpace hit) there
    (RoundIsometricPatchTrace.normal_image motion (here.smoothAt.differentiableAt (by simp)) (unit.2 _ _ here))
    (unit.2 _ _ there)

theorem transport_of_anchor {dim : ℕ} {surface : Set (Sphere (dim+1))} {normal : Space (dim+2) → Space (dim+2)}
    (connected : IsConnected surface) (regular : Regular dim (inSpace surface))
    (cont : ContinuousOn normal (inSpace surface)) (unit : UnitNormal dim (inSpace surface) normal)
    (motion : Space (dim+2) ≃ₗᵢ[ℝ] Space (dim+2)) (preserves : motion '' inSpace surface = inSpace surface)
    {anchor : Space (dim+2)} (member : anchor ∈ inSpace surface) (agrees : normal (motion anchor) = motion (normal anchor)) :
    ∀ point ∈ inSpace surface, normal (motion point) = motion (normal point) := by
  have mapped : MapsTo motion (inSpace surface) (inSpace surface) := fun point hit => preserves ▸ mem_image_of_mem _ hit
  have length (point) (hit : point ∈ inSpace surface) : ‖motion (normal point)‖ = 1 :=
    (motion.norm_map _).trans (RoundVar.unitNormal_at regular unit hit).1
  rcases constant_choice (connected.isPreconnected.image _ continuous_subtype_val.continuousOn)
    (cont.comp motion.continuous.continuousOn mapped) (motion.continuous.comp_continuousOn cont)
    length (fun _ hit => transport_options regular unit motion preserves hit) with same | opposite
  · exact fun _ hit => same hit
  · have atAnchor := agrees.symm.trans (opposite member)
    change motion (normal anchor) = -motion (normal anchor) at atAnchor
    have vanish := congrArg norm (sub_eq_zero.mpr atAnchor)
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, length _ member, norm_zero] at vanish
    norm_num at vanish

theorem unit_neg {dim amb : ℕ} {carrier : Set (Space amb)} {normal : Space amb → Space amb}
    (unit : UnitNormal dim carrier normal) : UnitNormal dim carrier (-normal) := by
  refine ⟨fun point patch here => (unit.1 point patch here).neg, ?_⟩
  intro point patch here
  obtain ⟨length, radial, tangent⟩ := unit.2 _ _ here
  simpa only [NormalAt, Pi.neg_apply, norm_neg, inner_neg_right, neg_eq_zero] using And.intro length (And.intro radial tangent)

end Cartan.ConnectedPatchNormalSigns
