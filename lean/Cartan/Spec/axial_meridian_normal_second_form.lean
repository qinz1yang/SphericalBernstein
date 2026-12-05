import Cartan.Defs
import Cartan.Lib.AxialTraceCharts

namespace Cartan.Spec

/-- The displayed normal has unit length and is orthogonal to the radius and the fixed-direction tangents. Pairing the fixed-direction second derivatives with it divides the source second form by the product of the two lengths. -/
def axial_meridian_normal_second_form : Prop :=
  ∀ (dim : ℕ) (scale : ℝ), 0 < scale → scale ≤ 1 → ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7) (source : Cartan.Round.Patch 5 7), source.At (Cartan.Round.inSpace surface) point → ∀ normal : Cartan.Round.Space 7, Cartan.Round.NormalAt source normal → ∀ direction : Cartan.Round.Space dim, ‖direction‖ = 1 → let meridian := Cartan.AxialTraceCharts.meridianPatch scale source direction; let lifted := Cartan.Axial.liftNormal scale normal direction; let length := Cartan.Axial.dilationLength scale (Cartan.Round.axial point); let normalLen := Cartan.Axial.normalLength scale (Cartan.Round.axial normal); Cartan.Round.NormalAt meridian lifted ∧ Cartan.Round.secondForm meridian.chart meridian.base lifted = (1 / (length * normalLen)) • Cartan.Round.secondForm source.chart source.base normal

end Cartan.Spec
