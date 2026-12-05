import Cartan.Defs
import Cartan.Lib.MeridianAngularCube

namespace Cartan.Spec

/-- For every regular meridian the closed angular cube over the open chamber covers exactly the ambient vectors of its positive samples. If distinct sites have disjoint orbits, the product parametrization is injective on the open angular cube over the chamber. -/
def meridian_angle_cube_presentation : Prop :=
  ∀ (dim : ℕ) (axis : Cartan.MeridianAngularCube.AxisChart dim) (flag : Cartan.MeridianAngularCube.FlagChart) (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.FoldedEndpointOrbits.RegularMeridian sectionMap → let chart := Cartan.MeridianAngularCube.chart axis flag sectionMap; Subtype.val '' (Cartan.FoldedEndpointOrbits.positiveSamples (dim + 1) sectionMap) = chart '' (Cartan.MeridianAngularCube.closedDomain dim) ∧ (Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit (dim + 1) (sectionMap site.1 site.2)) → Set.InjOn chart (Cartan.MeridianAngularCube.openDomain dim))

end Cartan.Spec
