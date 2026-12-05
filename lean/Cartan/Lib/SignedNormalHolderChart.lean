import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.PhysicalHolderJetBounds

noncomputable section

open Set Filter Topology

namespace Cartan.SignedNormalHolderChart

open FoldedGateNormalChart PhysicalHolderJetBounds

structure Collar (dim : ℕ) (surface : Set (Sphere (dim + 5))) where
  foot : Vec (dim + 6) → Vec (dim + 6)
  cutoff : Vec (dim + 6) → ℝ
  region : Set (Vec (dim + 6))
  openRegion : IsOpen region
  footSmooth : ContDiff ℝ Round.smoothOrder foot
  cutoffSmooth : ContDiff ℝ Round.smoothOrder cutoff
  compactCutoff : HasCompactSupport cutoff
  inside : tsupport cutoff ⊆ region
  maps : MapsTo foot region (Round.inSpace surface)
  fixes : ∀ point ∈ Round.inSpace surface, foot point = point ∧ cutoff point = 1

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))}

def Collar.sections (collar : Collar dim surface) (order : ℕ) : Submodule ℝ (Ambient dim order) where
  carrier := {field | SignedOn dim surface (valueMap field) ∧
    ∀ point, valueMap field point = collar.cutoff point * valueMap field (collar.foot point)}
  zero_mem' := by
    refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ => (neg_zero (G := ℝ)).symm⟩, ?_⟩
    intro point
    exact (mul_zero _).symm
  add_mem' := by
    intro left right hl hr
    refine ⟨⟨fun rot orth point hp => congrArg₂ (· + ·) (hl.1.1 rot orth point hp) (hr.1.1 rot orth point hp), ?_⟩, ?_⟩
    · intro point hp
      exact (congrArg₂ (· + ·) (hl.1.2 point hp) (hr.1.2 point hp)).trans (neg_add ..).symm
    · intro point
      exact (congrArg₂ (· + ·) (hl.2 point) (hr.2 point)).trans (mul_add ..).symm
  smul_mem' := by
    intro scalar field member
    refine ⟨⟨fun rot orth point hp => congrArg (scalar * ·) (member.1.1 rot orth point hp), ?_⟩, ?_⟩
    · intro point hp
      exact (congrArg (scalar * ·) (member.1.2 point hp)).trans (mul_neg ..)
    · intro point
      exact (congrArg (scalar * ·) (member.2 point)).trans (mul_left_comm ..)

private theorem closed_forall {Base : Type*} [TopologicalSpace Base] {Index : Sort*}
    {pred : Index → Base → Prop} (closed : ∀ index, IsClosed {base | pred index base}) :
    IsClosed {base | ∀ index, pred index base} := by
  rw [ofPred_forall]
  exact isClosed_iInter closed

theorem Collar.sections_closed (collar : Collar dim surface) (order : ℕ) :
    IsClosed (collar.sections order : Set (Ambient dim order)) := by
  apply IsClosed.inter
  · apply IsClosed.inter
    · apply closed_forall; intro rotation
      apply closed_forall; intro orthogonal
      apply closed_forall; intro point
      apply closed_forall; intro _
      exact isClosed_eq (evaluation (act rotation orthogonal point)).continuous (evaluation point).continuous
    · apply closed_forall; intro point
      apply closed_forall; intro _
      exact isClosed_eq (evaluation (reflection dim point)).continuous (evaluation point).continuous.neg
  · apply closed_forall; intro point
    exact isClosed_eq (evaluation point).continuous ((evaluation (collar.foot point)).continuous.const_mul _)

instance (collar : Collar dim surface) (order : ℕ) : CompleteSpace (collar.sections order) :=
  @IsClosed.completeSpace_coe _ _ _ _ (collar.sections_closed order)

abbrev Collar.rep (collar : Collar dim surface) {order : ℕ} (height : collar.sections order) :=
  valueMap height.val

theorem Collar.smallJet_of_norm_lt (collar : Collar dim surface) {order : ℕ}
    (height : collar.sections order) {radius : ℝ} (small : ‖height‖ < radius) :
    SmallJet dim surface order radius (collar.rep height) :=
  fun degree allowed point _ => ((jetBound_norm height.val).bounded degree allowed point (mem_univ _)).trans_lt small

def JacobiAction (collar : Collar dim surface) (normal : Vec (dim + 6) → Vec (dim + 6))
    (force : Vec (dim + 6) → ℝ) (time : unitInterval)
    (operator : collar.sections 2 →L[ℝ] collar.sections 0) : Prop :=
  ∀ height point (patch : Round.Patch (dim + 4) (dim + 6)), patch.At (Round.inSpace surface) point →
    collar.rep (operator height) point =
      Round.jacobi patch.chart patch.base (normal point) (collar.rep height ∘ patch.chart) -
        (1 - (time : ℝ)) * (fderiv ℝ force point) (collar.rep height point • normal point)

theorem graph_eq_of_agree (normal : Vec (dim + 6) → Vec (dim + 6)) {left right : Vec (dim + 6) → ℝ}
    (agree : EqOn left right (Round.inSpace surface)) : Round.graph surface normal left = Round.graph surface normal right := by
  apply congrArg (Subtype.val ⁻¹' ·)
  exact image_congr fun point member => congrArg (Round.normalPoint point (normal point)) (agree member)

end Cartan.SignedNormalHolderChart
