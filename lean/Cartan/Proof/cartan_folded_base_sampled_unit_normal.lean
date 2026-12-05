import Cartan.Spec.cartan_folded_base_sampled_unit_normal
import Cartan.Lib.PhysicalFoldedTangentPairing
import Cartan.Lib.PhysicalFoldedNormalization

open Set Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.Proof

open PhysicalTubeTransfer PhysicalFoldedRealizations PhysicalFoldedNormalization PhysicalFoldedTangentPairing

theorem cartan_folded_base_sampled_unit_normal : Cartan.Spec.cartan_folded_base_sampled_unit_normal := by
  classical
  intro coverage dim center allowed bounds base samples embedded
  have positive : 0 < dim := by rcases allowed with h | h <;> omega
  let position := rawPosition dim center
  let cofactor := rawNormal dim center
  let imagePoint (foot : Sphere (dim+4)) := (base foot).val
  let unitField (foot : Sphere (dim+4)) := direction (cofactor foot.val)
  let normal : AmbientField dim := Function.extend imagePoint unitField 0
  have inj : Function.Injective imagePoint := Subtype.val_injective.comp embedded.isEmbedding.injective
  have restrict (foot : Sphere (dim+4)) : normal (base foot).val = unitField foot := inj.extend_apply unitField 0 foot
  have pos_eq : (fun foot : Sphere (dim+4) => (base foot).val) = fun foot => direction (position foot.val) := by
    funext foot
    obtain ⟨beta,hb,label,hl,rotation,axis,unit,eq⟩ := coverage dim positive foot
    exact (samples beta hb label hl rotation axis unit foot eq).trans
      (eq ▸ (realized_pair bounds rotation axis unit beta label).1.symm)
  have properties (foot : Sphere (dim+4)) : ContDiffAt ℝ ∞ position foot.val ∧ ContDiffAt ℝ ∞ cofactor foot.val ∧
      position foot.val ≠ 0 ∧ cofactor foot.val ≠ 0 ∧ ⟪cofactor foot.val, position foot.val⟫_ℝ = 0 ∧
      ∀ vel, ⟪foot.val,vel⟫_ℝ = 0 → ⟪cofactor foot.val, fderiv ℝ position foot.val vel⟫_ℝ = 0 := by
    obtain ⟨beta,_,label,_,rotation,axis,unit,eq⟩ := coverage dim positive foot
    rw [eq]
    have smooth := raw_smooth bounds rotation axis beta label
    have raw := raw_properties bounds rotation axis unit beta label
    exact ⟨smooth.1,smooth.2,raw.1,raw.2.1,raw.2.2,raw_perpendicular bounds rotation axis unit beta label⟩
  refine ⟨normal, ⟨embedded, ?_, ?_, ?_⟩, ?_⟩
  · rw [show (fun foot : Sphere (dim+4) => normal (base foot).val) = unitField from funext restrict]
    intro foot
    have prop := properties foot
    exact (direction_smooth prop.2.1 prop.2.2.2.1).comp_contMDiffAt (contMDiff_coe_sphere foot)
  · rintro point ⟨_,⟨foot,rfl⟩,rfl⟩
    rw [restrict]
    have prop := properties foot
    have same := congrFun pos_eq foot
    change (base foot).val = direction (position foot.val) at same
    change ‖direction (cofactor foot.val)‖ = 1 ∧ ⟪(base foot).val,direction (cofactor foot.val)⟫_ℝ = 0
    rw [same]
    constructor
    · simp [direction, norm_smul, prop.2.2.2.1]
    · rw [real_inner_comm]; simp [direction, real_inner_smul_left, real_inner_smul_right, prop.2.2.2.2.1]
  · intro foot vel
    rw [restrict, pos_eq]
    have prop := properties foot
    exact sphere_perpendicular prop.1 prop.2.2.1 prop.2.2.2.2.1 prop.2.2.2.2.2 vel
  · intro beta _ label _ rotation axis unit foot eq
    change normal (base foot).val = _
    rw [restrict]
    change direction (cofactor foot.val) = _
    rw [eq]
    exact (realized_pair bounds rotation axis unit beta label).2

end Cartan.Proof
