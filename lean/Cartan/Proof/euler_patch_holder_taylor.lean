import Cartan.Spec.euler_patch_holder_taylor
import Cartan.Lib.EulerTaylorLinearAssembly
import Cartan.Lib.EulerTaylorPatchPullback

namespace Cartan.Proof

theorem euler_patch_holder_taylor : Cartan.Spec.euler_patch_holder_taylor := by
  intro dim center normal atlas time height strong chartBounds
  let chartField := fun index (param : ℝ × strong.Carrier) =>
    PhysicalEulerAtlas.chartValue (atlas.patch index).chart normal param.1
      ((height + strong.rep param.2) ∘ (atlas.patch index).chart)
  apply EulerTaylorLinearAssembly.sum_taylor (field := fun index param =>
    EulerTaylorPatchPullback.transfer (atlas.patch index) (chartField index param))
  intro index
  obtain ⟨factor, positive, control⟩ := EulerTaylorPatchPullback.transfer_bound (atlas.patch index)
  exact EulerTaylorLinearAssembly.map_taylor _ positive control (chartBounds index)

end Cartan.Proof
