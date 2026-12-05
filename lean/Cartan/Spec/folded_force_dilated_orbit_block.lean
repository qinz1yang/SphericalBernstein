import Cartan.Defs
import Cartan.Lib.SlabForceCone
import Cartan.Lib.FoldedPhysicalTraceFrame
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- The three matrix gap ratios and the axial orbit multiplicity give the compact orbit force times the common dilation factor in the physical trace. -/
def folded_force_dilated_orbit_block : Prop :=
  ∀ dim : ℕ, 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; ∀ (points : Cartan.Field (Cartan.Vec 4)) (beta label : ℝ), let point := points beta label; let normal := Cartan.compactNormal points beta label; let physical := Cartan.Folded.dilatedSection param points; ‖point‖ = 1 → point 2 ≠ 0 → (∀ index : Fin 3, Cartan.gap point.ofLp index ≠ 0) → Cartan.compactNormal physical beta label = (Cartan.SlabForceCone.normalLength param normal)⁻¹ • Cartan.FoldedMeridianUndilation.stretch (Real.sqrt param) normal → (Cartan.physicalGeometry dim physical beta label).trace = Cartan.FoldedPhysicalTraceFrame.meridianTrace physical (beta, label) + (Cartan.SlabForceCone.rayLength param point / Cartan.SlabForceCone.normalLength param normal) * Cartan.SlabForceCone.orbit points beta label

end Cartan.Spec
