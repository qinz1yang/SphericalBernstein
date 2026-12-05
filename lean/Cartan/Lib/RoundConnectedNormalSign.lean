import Cartan.Lib.RoundPatchNormalLine
import Cartan.Lib.RoundNormalAreaCoordinates
import Cartan.Lib.NormalTubeCoords

open Set
open scoped InnerProductSpace

namespace Cartan.RoundConnectedNormalSign

open Round

theorem unit_eq_or_neg_on {dim : ℕ} {surface : Set (Sphere (dim + 1))}
    {normal other : Space (dim + 2) → Space (dim + 2)}
    (regular : Regular dim (inSpace surface)) (connected : IsPreconnected surface)
    (unit : UnitNormal dim (inSpace surface) normal)
    (otherUnit : UnitNormal dim (inSpace surface) other) :
    EqOn other normal (inSpace surface) ∨ EqOn other (-normal) (inSpace surface) := by
  let pairing := fun point => ⟪other point, normal point⟫_ℝ
  have sphere : ∀ point ∈ inSpace surface, ‖point‖ = 1 := fun _ => NormalTube.sphere_of_mem
  have continuous : ContinuousOn pairing (inSpace surface) := by
    apply RoundAreaTransport.continuousOn_of_chartwise regular sphere unit
    intro patch atPatch
    exact (otherUnit.1 _ _ atPatch).continuousAt.inner (unit.1 _ _ atPatch).continuousAt
  have options (point) (member : point ∈ inSpace surface) :
      (other point = normal point ∧ pairing point = 1) ∨
      (other point = -normal point ∧ pairing point = -1) := by
    obtain ⟨patch, atPatch⟩ := regular point member
    have normOne := (unit.2 point patch atPatch).1
    rcases RoundPatchNormalLine.unit_unique sphere atPatch (unit.2 _ _ atPatch)
        (otherUnit.2 _ _ atPatch) with same | opposite
    · exact Or.inl ⟨same, by simp [pairing, same, normOne]⟩
    · exact Or.inr ⟨opposite, by simp [pairing, opposite, normOne]⟩
  have carrierConnected : IsPreconnected (inSpace surface) :=
    connected.image Subtype.val continuous_subtype_val.continuousOn
  have nonzero (point) (member : point ∈ inSpace surface) : pairing point ≠ 0 := by
    rcases options point member with ⟨_, value⟩ | ⟨_, value⟩ <;> rw [value] <;> norm_num
  rcases carrierConnected.mapsTo_Ioi_or_Iio continuous nonzero with positive | negative
  · left
    intro point member
    have sign : 0 < pairing point := positive member
    rcases options point member with ⟨same, _⟩ | ⟨_, value⟩
    · exact same
    · linarith
  · right
    intro point member
    have sign : pairing point < 0 := negative member
    rcases options point member with ⟨_, value⟩ | ⟨opposite, _⟩
    · linarith
    · exact opposite

end Cartan.RoundConnectedNormalSign
