import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayAtlas

namespace Cartan.Spec

/-- The even radius change and matrix normalization are jointly locally Lipschitz on the punctured base. On either time sheet and every positive multiple of a unit source direction they recover the exponential radius and the unit direction. -/
def folded_doubled_radius_direction_chart : Prop :=
  ∀ param : ℝ, 0 < param → let chart : Cartan.AngularCylinder.Point 5 → Cartan.AngularCylinder.Point 5 := fun point => (Real.sqrt param * Real.sinh |point.1|, Cartan.direction point.2); LocallyLipschitzOn Cartan.FoldedDoubledRayAtlas.puncturedBase chart ∧ ∀ (logq label : ℝ) (rotation : Cartan.FoldedBindingDisk.Rotation) (time : ℝ), |time| = Cartan.AngularCylinder.stripTime param (Real.exp logq) → ∀ scale : ℝ, 0 < scale → chart (time, scale • Cartan.FoldedDoubledRayAtlas.sourceDirection rotation label) = (Real.exp logq, Cartan.FoldedDoubledRayAtlas.sourceDirection rotation label)

end Cartan.Spec
