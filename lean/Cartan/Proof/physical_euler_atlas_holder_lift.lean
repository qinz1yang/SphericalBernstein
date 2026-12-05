import Cartan.Spec.physical_euler_atlas_holder_lift
import Cartan.Lib.PhysicalEulerHolderPatch
import Cartan.Lib.PhysicalEulerTraceGerms
import Cartan.Lib.PhysicalSignedHolderCoordinates

noncomputable section

namespace Cartan.Proof

open Set Filter PhysicalDistanceSchauder PhysicalDistanceHomotopy PhysicalEulerAtlas PhysicalHolderAmbient
open PhysicalHolderJetBounds PhysicalEulerChartSampling
open scoped Topology

theorem physical_euler_atlas_holder_lift : Cartan.Spec.physical_euler_atlas_holder_lift := by
  classical
  intro dim center normal tube atlas time height strong target holder short signed
  obtain ⟨rep, bound, agrees, hrep⟩ := holder
  obtain ⟨baseHeight, baseEq, _⟩ := ambient_of_jetBound hrep
  have baseAgrees : EqOn (valueMap baseHeight) height (centerSet dim center) := baseEq ▸ agrees
  let base : ℝ × Ambient dim 2 := (time, baseHeight)
  have shortBase : ∀ x ∈ centerSet dim center, |valueMap base.2 x| < 1/1024 := fun x hx => baseAgrees hx ▸ short x hx
  choose model regular localEq using fun idx => PhysicalEulerHolderPatch.patch_model tube (atlas.patch idx) base shortBase
  let family (p : ℝ × Ambient dim 2) := ∑ idx, model idx p
  have familyReg : ContDiffAt ℝ 1 family base := ContDiffAt.sum fun idx _ => regular idx
  have summed : ∀ᶠ p in 𝓝 base, valueMap (family p) = field atlas normal p.1 (valueMap p.2) := by
    filter_upwards [eventually_all.mpr localEq] with p hp
    funext x
    change (∑ idx, model idx p) x = _
    rw [contDiffHolderSpace_sum_apply]
    exact Finset.sum_congr rfl fun idx _ => hp idx x
  let inputs (p : ℝ × strong.Carrier) : ℝ × Ambient dim 2 := (p.1, baseHeight + ambientRep strong p.2)
  have inputReg : ContDiff ℝ 1 inputs := contDiff_fst.prodMk (contDiff_const.add ((ambientRep strong).contDiff.comp contDiff_snd))
  have atBase : inputs (time,0) = base := by simp [inputs,base]
  let ambient := family ∘ inputs
  have ambientReg : ContDiffAt ℝ 1 ambient (time,0) := (atBase.symm ▸ familyReg).comp (time,0) inputReg.contDiffAt
  have combined : ∀ᶠ p : ℝ × strong.Carrier in 𝓝 (time,0), valueMap (ambient p) =
      field atlas normal p.1 (height + strong.rep p.2) := by
    have near : Tendsto inputs (𝓝 (time,0)) (𝓝 base) := atBase ▸ inputReg.continuous.continuousAt.tendsto
    filter_upwards [near.eventually summed] with p hp
    apply hp.trans
    apply PhysicalEulerTraceGerms.field_congr
    intro x hx
    change valueMap baseHeight x + strong.rep p.2 x = height x + strong.rep p.2 x
    rw [baseAgrees hx]
  have ambientSigned : ∀ᶠ p in 𝓝 (time,0), SignedTrace dim center (valueMap (ambient p)) := by
    filter_upwards [combined, signed] with p hp hs
    exact hp ▸ hs
  obtain ⟨residual, smooth, represented⟩ := PhysicalSignedHolderCoordinates.local_realization target ambient ambientReg ambientSigned
  refine ⟨residual, smooth, ?_⟩
  filter_upwards [represented, combined] with p hp eq
  exact eq ▸ hp

end Cartan.Proof
