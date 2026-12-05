import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- Localize the limiting form identity on each radius-two chart ball with the weighted chart pullback of the Hölder load. -/
def physical_weak_trace_localizes_holder_load : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas dim center) (form : Cartan.PhysicalHessianEnergyCore.Form (Cartan.PhysicalHessianEnergyCore.Test dim center)) (rhs : Cartan.PhysicalDistanceHomotopy.Height dim) (sequence : ℕ → Cartan.PhysicalHessianEnergyCore.Test dim center), Cartan.PhysicalHessianEnergyCore.Localizes atlas form → Cartan.PhysicalDistanceSchauder.SignedTrace dim center rhs → Cartan.PhysicalDistanceSchauder.HasHolderTrace dim center 0 rhs → (∀ test, Filter.Tendsto (fun index => form (sequence index) test) Filter.atTop (nhds (Cartan.PhysicalDistanceSchauder.massPair dim center rhs test.val))) → ∀ patchIndex, ∃ (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients (dim + 4)) (load : Cartan.Vec (dim + 4) → ℝ) (bound : ℝ), Set.EqOn load (fun point => coeff.weight point * rhs ((atlas.patch patchIndex).chart point)) (Cartan.PhysicalSchauderAtlas.ball (dim + 4) 2) ∧ Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball (dim + 4) 2) 0 (1 / 8) bound load ∧ ∀ probe, Cartan.PhysicalHessianEnergyCore.BallProbe probe → Filter.Tendsto (fun index => coeff.action ((sequence index).val ∘ (atlas.patch patchIndex).chart) probe) Filter.atTop (nhds (Cartan.PhysicalHessianEnergyCore.ballLoad load probe))

end Cartan.Spec
