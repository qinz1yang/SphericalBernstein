import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- Taking the square root of the five-dimensional determinant multiplier gives the normal length divided by the square root of the scale and the sixth power of the dilation length. -/
def axial_horizontal_area_scalar : Prop :=
  ∀ scale height component : ℝ, 0 < scale → scale ≤ 1 → let length := Cartan.Axial.dilationLength scale height; Real.sqrt (((length ^ 2)⁻¹) ^ 5 * (1 + ((scale⁻¹ - 1) / length ^ 2) * (1 - height ^ 2 - component ^ 2))) = Cartan.Axial.normalLength scale component / (Real.sqrt scale * length ^ 6)

end Cartan.Spec
