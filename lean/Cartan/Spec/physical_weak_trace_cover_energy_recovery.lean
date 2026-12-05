import Cartan.Defs
import Cartan.Lib.PhysicalWeakTraceLimit

namespace Cartan.Spec

/-- Use the trace-space representation and the finite energy-cover inequality to upgrade local convergence to energy convergence to the strong representative. -/
def physical_weak_trace_cover_energy_recovery : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas dim center) (strong : Cartan.PhysicalDistanceSchauder.TraceSpace dim center 2) (sequence : ℕ → Cartan.PhysicalHessianEnergyCore.Test dim center) (localValue : Fin atlas.count → Cartan.Vec (dim + 4) → ℝ) (field : Cartan.PhysicalDistanceHomotopy.Height dim) (bound : ℝ), Cartan.PhysicalHessianEnergyCore.AtlasEnergy atlas → Cartan.PhysicalDistanceSchauder.SignedTrace dim center field → Cartan.PhysicalDistanceSchauder.jetBound dim 2 bound field → (∀ patchIndex, Set.EqOn (field ∘ (atlas.patch patchIndex).chart) (localValue patchIndex) (Cartan.PhysicalSchauderAtlas.ball (dim + 4) 1)) → (∀ patchIndex, Cartan.PhysicalWeakTraceLimit.ConvergesOnBall 1 (fun index => (sequence index).val ∘ (atlas.patch patchIndex).chart) (localValue patchIndex) (gradient (localValue patchIndex))) → ∃ value : strong.Carrier, Cartan.PhysicalHessianEnergyCore.EnergyLimit Cartan.PhysicalHessianEnergyCore.energySq sequence (Cartan.PhysicalHessianEnergyCore.asTest strong value)

end Cartan.Spec
