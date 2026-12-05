import Cartan.Spec.round_signed_holder_kernel_transfer
import Cartan.Lib.RoundJacobiKernelRegularity
import Cartan.Lib.SignedGraphResidualReadout
import Cartan.Lib.SignedHolderCutoffRegularity

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open Round SignedNormalHolderChart

theorem round_signed_holder_kernel_transfer : Cartan.Spec.round_signed_holder_kernel_transfer := by
  intro dim surface normal force time hypersurface forcing kernel collar operator action height annihilated
  have fieldEq (point) (patch : Patch (dim + 4) (dim + 6)) (here : patch.At (inSpace surface) point) :
      jacobi patch.chart patch.base (normal point) (collar.rep height ∘ patch.chart) =
        (1 - (time : ℝ)) * (fderiv ℝ force point) (collar.rep height point • normal point) := by
    have identity := action height point patch here
    rw [annihilated] at identity
    exact sub_eq_zero.mp identity.symm
  apply (SignedGraphResidualReadout.section_zero_iff collar height).2
  apply kernel (collar.rep height) ?_ height.property.1 fieldEq
  intro point patch here
  obtain ⟨_, domain, baseMem, param⟩ := here
  have atBase (loc) (member : loc ∈ domain) :
      (⟨patch.chart, loc⟩ : Patch (dim + 4) (dim + 6)).At (inSpace surface) (patch.chart loc) :=
    ⟨rfl, domain, member, param⟩
  have normalAt (loc) (member : loc ∈ domain) := hypersurface.unit.1 _ _ (atBase loc member)
  let weight := fun loc => (1 - (time : ℝ)) * (fderiv ℝ force (patch.chart loc)) (normal (patch.chart loc))
  have weightReg : ContDiffOn ℝ ∞ weight domain := by
    intro loc member
    have forceDeriv := (forcing.1.contDiffAt (x := patch.chart loc)).fderiv_right (m := ∞) (by simp)
    exact (contDiffAt_const.mul ((forceDeriv.comp loc (param.2.1.contDiffAt (param.1.mem_nhds member))).clm_apply
      (normalAt loc member))).contDiffWithinAt
  have initial := SignedHolderCutoffRegularity.rep_comp_localHolder collar height param.1 param.2.1
  apply ContDiffOn.contDiffAt (s := domain) _ (param.1.mem_nhds baseMem)
  apply RoundJacobiKernelRegularity.smooth_of_jacobi (normals := normal ∘ patch.chart) (by omega)
    param (fun loc member => (normalAt loc member).contDiffWithinAt) weightReg (by norm_num) (by norm_num) initial
  intro loc member
  have localized := fieldEq _ _ (atBase loc member)
  change jacobi patch.chart loc (normal (patch.chart loc)) (collar.rep height ∘ patch.chart) = _ at localized ⊢
  rw [localized]
  simp only [weight, map_smul, smul_eq_mul, Function.comp_apply]
  ring

end Cartan.Proof
