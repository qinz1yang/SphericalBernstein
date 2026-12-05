import Cartan.Defs
import Cartan.Lib.SlabForceCone
import Cartan.Lib.FoldedPhysicalTraceFrame

namespace Cartan.Spec

/-- With the transported normal, the meridian trace of the spherical link equals the compact stretched cone contraction times the stretched ray length divided by the normal length. -/
def folded_force_dilated_meridian_block : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (points : Cartan.Field (Cartan.Vec 4)) (beta label : ℝ), ContDiffAt ℝ 2 (Function.uncurry points) (beta, label) → ‖points beta label‖ = 1 → let point := points beta label; let normal := Cartan.compactNormal points beta label; let physical := Cartan.Folded.dilatedSection param points; normal ≠ 0 → Cartan.compactNormal physical beta label = (Cartan.SlabForceCone.normalLength param normal)⁻¹ • Cartan.FoldedMeridianUndilation.stretch (Real.sqrt param) normal → Cartan.FoldedPhysicalTraceFrame.meridianTrace physical (beta, label) = (Cartan.SlabForceCone.rayLength param point / Cartan.SlabForceCone.normalLength param normal) * Cartan.SlabForceCone.meridian param points beta label

end Cartan.Spec
