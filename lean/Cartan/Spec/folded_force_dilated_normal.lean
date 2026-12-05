import Cartan.Defs
import Cartan.Lib.SlabForceCone

namespace Cartan.Spec

/-- Axial stretching and radial normalization transport the oriented normal by the normalized inverse transpose. Multiplying the physical nonaxial radius by the stretched ray length recovers the compact nonaxial radius. -/
def folded_force_dilated_normal : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (points : Cartan.Field (Cartan.Vec 4)) (beta label : ℝ), DifferentiableAt ℝ (Function.uncurry points) (beta, label) → ‖points beta label‖ = 1 → let normal := Cartan.compactNormal points beta label; normal ≠ 0 → let physical := Cartan.Folded.dilatedSection param points; Cartan.compactNormal physical beta label = (Cartan.SlabForceCone.normalLength param normal)⁻¹ • Cartan.FoldedMeridianUndilation.stretch (Real.sqrt param) normal ∧ Real.sqrt (1 - (physical beta label 2) ^ 2) * Cartan.SlabForceCone.rayLength param (points beta label) = Real.sqrt (1 - (points beta label 2) ^ 2)

end Cartan.Spec
