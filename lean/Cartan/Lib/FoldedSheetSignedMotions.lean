import Cartan.Lib.ConnectedPatchNormalSigns
import Cartan.Lib.EquatorMeridianNormalCalculus
import Cartan.Lib.FoldedGateNormalChart

noncomputable section

open Set Function
open scoped InnerProductSpace

namespace Cartan.FoldedSheetSignedMotions

open Round FoldedGateNormalChart EquatorMeridianNormalCalculus

private theorem reflected_carrier {dim : ℕ} {surface : Set (Sphere (dim+5))} (preserve : sigma '' surface = surface) :
    reflection dim '' inSpace surface = inSpace surface := by
  calc
    _ = (Subtype.val : Sphere (dim+5) → _) '' (sigma '' surface) := by rw [inSpace,image_image,image_image]; rfl
    _ = _ := by rw [preserve]; rfl

theorem signed_graph {dim : ℕ} {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
    {height : Vec (dim+6) → ℝ} (signed : SignedHypersurface dim base normal) (odd : SignedOn dim base height)
    {field : Vec (dim+6) → Vec (dim+6)}
    (closed : ClosedSurface (dim+4) (graph base normal height)) (connected : IsConnected (graph base normal height))
    (invariance : invariant (graph base normal height)) (reflected : sigma '' graph base normal height = graph base normal height)
    (unit : UnitNormal (dim+4) (inSpace (graph base normal height)) field)
    (positive : ∀ point ∈ inSpace base, 0 < ⟪field (normalPoint point (normal point) (height point)),
      normalDirection point (normal point) (height point)⟫_ℝ) : SignedHypersurface dim (graph base normal height) field := by
  let move := fun point => normalPoint point (normal point) (height point)
  let ray := fun point => normalDirection point (normal point) (height point)
  have decompose {target} (inside : target ∈ inSpace (graph base normal height)) : ∃ point ∈ inSpace base, move point = target := by
    obtain ⟨spherePoint,belongs,rfl⟩ := inside
    exact belongs
  refine ⟨closed,connected,invariance,reflected,unit,?_,?_⟩
  · intro rotation orthogonal target inside
    let motion := actionEquiv rotation orthogonal
    obtain ⟨point,member,rfl⟩ := decompose inside
    have moved : motion point ∈ inSpace base := (signed.invariantImage rotation orthogonal).subset (mem_image_of_mem (act rotation orthogonal) member)
    have normalEq : normal (motion point) = motion (normal point) := signed.rotated _ _ _ member
    have heightEq : height (motion point) = height point := odd.1 _ _ _ member
    have pointEq : move (motion point) = motion (move point) := by simp only [move,normalPoint,normalEq,heightEq,map_add,map_smul]
    have rayEq : ray (motion point) = motion (ray point) := by simp only [ray,normalDirection,normalEq,heightEq,map_add,map_smul]
    have after : 0 < ⟪field (motion (move point)),motion (ray point)⟫_ℝ := by
      rw [← pointEq, ← rayEq]; exact positive _ moved
    have options := ConnectedPatchNormalSigns.transport_options closed.2.2 unit motion (invariance rotation orthogonal) inside
    rcases options with same | negated
    · exact same
    · rw [negated,inner_neg_left,motion.inner_map_map] at after
      exact False.elim ((not_lt_of_ge (le_of_lt (positive point member))) (neg_pos.mp after))
  · intro target inside
    let motion := reflection dim
    obtain ⟨point,member,rfl⟩ := decompose inside
    have moved : motion point ∈ inSpace base := reflected_carrier signed.reflectedImage ▸ mem_image_of_mem motion member
    have normalEq : normal (motion point) = -motion (normal point) := signed.reflected _ member
    have heightEq : height (motion point) = -height point := odd.2 _ member
    have pointEq : move (motion point) = motion (move point) := by
      simp only [move,normalPoint,normalEq,heightEq,Real.cos_neg,Real.sin_neg,map_add,map_smul,neg_smul,smul_neg,neg_neg]
    have rayEq : ray (motion point) = -motion (ray point) := by
      simp only [ray,normalDirection,normalEq,heightEq,Real.cos_neg,Real.sin_neg,map_add,map_smul,map_neg,neg_smul,smul_neg,neg_add_rev,neg_neg]
      abel
    have after : 0 < ⟪field (motion (move point)),-motion (ray point)⟫_ℝ := by
      rw [← pointEq, ← rayEq]; exact positive _ moved
    rcases ConnectedPatchNormalSigns.transport_options closed.2.2 unit motion (reflected_carrier reflected) inside with same | negated
    · rw [same,inner_neg_right,motion.inner_map_map] at after
      exact False.elim ((not_lt_of_ge (le_of_lt (positive point member))) (neg_pos.mp after))
    · exact negated

end Cartan.FoldedSheetSignedMotions
