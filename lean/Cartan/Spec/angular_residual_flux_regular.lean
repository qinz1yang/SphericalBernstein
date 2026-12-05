import Cartan.Defs
import Cartan.Lib.AxialAngularFlux

namespace Cartan.Spec

/-- The flux of an interior test is smooth along the surface and tangent to it. Its relative support lies in the upper interior. -/
def angular_residual_flux_regular : Prop :=
  ∀ (scale : ℝ), scale ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → let field := Cartan.AngularResidual.flux scale normal speed; Cartan.Round.SmoothAlong 5 (Cartan.Round.inSpace surface) field ∧ (∀ point ∈ Cartan.Round.inSpace surface, inner ℝ (field point) point = 0 ∧ inner ℝ (field point) (normal point) = 0) ∧ (∀ point ∈ surface, point.val ∈ closure (Function.support field ∩ Cartan.Round.inSpace surface) → point ∈ Cartan.Axial.interior surface)

end Cartan.Spec
