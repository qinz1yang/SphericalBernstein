import Cartan.Defs
import Cartan.Lib.PhysicalWeakTraceLimit

namespace Cartan.Spec

/-- Complete the restricted Cauchy sequence in the product of the two chart L² spaces and identify the limit vector as the weak gradient of the limit scalar. -/
def physical_weak_trace_chart_sobolev_completion : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas dim center) (sequence : ℕ → Cartan.PhysicalHessianEnergyCore.Test dim center), Cartan.PhysicalHessianEnergyCore.AtlasEnergy atlas → Cartan.PhysicalHessianEnergyCore.EnergyCauchy Cartan.PhysicalHessianEnergyCore.energySq sequence → ∀ patchIndex, ∃ (value : Cartan.Vec (dim + 4) → ℝ) (derivative : Cartan.Vec (dim + 4) → Cartan.Vec (dim + 4)), Cartan.PhysicalWeakTraceLimit.WeakPair 2 value derivative ∧ ∀ radius ≤ 2, Cartan.PhysicalWeakTraceLimit.ConvergesOnBall radius (fun index => (sequence index).val ∘ (atlas.patch patchIndex).chart) value derivative

end Cartan.Spec
