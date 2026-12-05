import Cartan.Lib.PhysicalHolderJetBounds
import Cartan.Lib.ClosedSubspaceLocalDifferentiability

noncomputable section

namespace Cartan.PhysicalSignedHolderCoordinates

open Set Filter PhysicalDistanceSchauder PhysicalHolderJetBounds
open scoped Topology

variable {dim order : ℕ} {center : PhysicalCenter}

theorem eq_of_rep_eqOn (target : TraceSpace dim center order) {left right : target.Carrier}
    (same : EqOn (target.rep left) (target.rep right) (centerSet dim center)) : left = right := by
  apply sub_eq_zero.mp
  apply target.faithful
  intro point member
  rw [map_sub]
  exact sub_eq_zero.mpr (same member)

def signedAmbient (dim : ℕ) (center : PhysicalCenter) (order : ℕ) : Submodule ℝ (Ambient dim order) where
  carrier := {field | SignedTrace dim center (valueMap field)}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => (neg_zero (G := ℝ)).symm⟩
  add_mem' := by
    intro left right hl hr
    refine ⟨fun rot orth point hp => congrArg₂ (· + ·) (hl.1 rot orth point hp) (hr.1 rot orth point hp), ?_⟩
    intro point hp
    exact (congrArg₂ (· + ·) (hl.2 point hp) (hr.2 point hp)).trans (neg_add ..).symm
  smul_mem' := by
    intro scalar field signed
    refine ⟨fun rot orth point hp => congrArg (scalar * ·) (signed.1 rot orth point hp), ?_⟩
    intro point hp
    exact (congrArg (scalar * ·) (signed.2 point hp)).trans (mul_neg ..)

private theorem forall_closed {Base : Type*} [TopologicalSpace Base] {Index : Sort*} {pred : Index → Base → Prop}
    (closed : ∀ idx, IsClosed {value | pred idx value}) : IsClosed {value | ∀ idx, pred idx value} := by
  rw [ofPred_forall]
  exact isClosed_iInter closed

theorem signedAmbient_closed : IsClosed (signedAmbient dim center order : Set (Ambient dim order)) := by
  apply IsClosed.inter
  · apply forall_closed; intro rotation
    apply forall_closed; intro orthogonal
    apply forall_closed; intro point
    apply forall_closed; intro _
    exact isClosed_eq (evaluation (act rotation orthogonal point)).continuous (evaluation point).continuous
  · apply forall_closed; intro point
    apply forall_closed; intro _
    exact isClosed_eq (evaluation (reflection dim point)).continuous (evaluation point).continuous.neg

variable (target : TraceSpace dim center order)

private theorem has_coordinate (field : signedAmbient dim center order) :
    ∃ value : target.Carrier, EqOn (target.rep value) (valueMap field.val) (centerSet dim center) := by
  obtain ⟨bound, _, control⟩ := target.traceBound
  obtain ⟨value, agrees, _⟩ := control _ _ field.property (jetBound_norm field.val)
  exact ⟨value, agrees⟩

def coordinate : signedAmbient dim center order →L[ℝ] target.Carrier := by
  let linear : signedAmbient dim center order →ₗ[ℝ] target.Carrier :=
    { toFun := fun field => (has_coordinate target field).choose
      map_add' := by
        intro left right
        apply eq_of_rep_eqOn target
        rw [map_add]
        intro point hp
        exact ((has_coordinate target (left + right)).choose_spec hp).trans
          (congrArg₂ (· + ·) ((has_coordinate target left).choose_spec hp).symm
            ((has_coordinate target right).choose_spec hp).symm)
      map_smul' := by
        intro scalar field
        apply eq_of_rep_eqOn target
        rw [map_smul]
        intro point hp
        exact ((has_coordinate target (scalar • field)).choose_spec hp).trans
          (congrArg (scalar * ·) ((has_coordinate target field).choose_spec hp).symm) }
  apply linear.mkContinuous target.traceBound.choose
  intro field
  obtain ⟨value, eq, estimate⟩ := target.traceBound.choose_spec.2 _ _ field.property (jetBound_norm field.val)
  have same : linear field = value := eq_of_rep_eqOn target ((has_coordinate target field).choose_spec.trans eq.symm)
  exact same ▸ estimate

theorem coordinate_eqOn (field : signedAmbient dim center order) :
    EqOn (target.rep (coordinate target field)) (valueMap field.val) (centerSet dim center) := by
  exact (has_coordinate target field).choose_spec

theorem local_realization {Domain : Type*} [NormedAddCommGroup Domain] [NormedSpace ℝ Domain]
    {base : Domain} (field : Domain → Ambient dim order) (regular : ContDiffAt ℝ 1 field base)
    (signed : ∀ᶠ x in 𝓝 base, SignedTrace dim center (valueMap (field x))) :
    ∃ residual : Domain → target.Carrier, ContDiffAt ℝ 1 residual base ∧
      ∀ᶠ x in 𝓝 base, EqOn (target.rep (residual x)) (valueMap (field x)) (centerSet dim center) := by
  obtain ⟨lift, smooth, agrees⟩ := ClosedSubspaceLocalDifferentiability.local_restriction
    (signedAmbient_closed (dim := dim) (center := center) (order := order)) regular signed
  exact ⟨coordinate target ∘ lift, (coordinate target).contDiff.contDiffAt.comp base smooth,
    agrees.mono fun x hx => hx ▸ coordinate_eqOn target (lift x)⟩

end Cartan.PhysicalSignedHolderCoordinates
