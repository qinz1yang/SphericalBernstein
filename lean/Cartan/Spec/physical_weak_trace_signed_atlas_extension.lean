import Cartan.Defs
import Cartan.Lib.PhysicalWeakTraceLimit

namespace Cartan.Spec

/-- The regular radius-one chart limits of a common sequence agree on overlaps and inherit its signed symmetry. The atlas partition gives a global ambient C²,¹⁄⁸ extension. -/
def physical_weak_trace_signed_atlas_extension : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas dim center) (sequence : ℕ → Cartan.PhysicalHessianEnergyCore.Test dim center) (localValue : Fin atlas.count → Cartan.Vec (dim + 4) → ℝ), Cartan.PhysicalSignedTube.SignedTube dim center normal → (∀ patchIndex, ∃ bound, Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball (dim + 4) (3 / 2)) 2 (1 / 8) bound (localValue patchIndex)) → (∀ patchIndex, Cartan.PhysicalWeakTraceLimit.ConvergesOnBall 1 (fun index => (sequence index).val ∘ (atlas.patch patchIndex).chart) (localValue patchIndex) (gradient (localValue patchIndex))) → ∃ (field : Cartan.PhysicalDistanceHomotopy.Height dim) (bound : ℝ), Cartan.PhysicalDistanceSchauder.SignedTrace dim center field ∧ Cartan.PhysicalDistanceSchauder.jetBound dim 2 bound field ∧ ∀ patchIndex, Set.EqOn (field ∘ (atlas.patch patchIndex).chart) (localValue patchIndex) (Cartan.PhysicalSchauderAtlas.ball (dim + 4) 1)

end Cartan.Spec
