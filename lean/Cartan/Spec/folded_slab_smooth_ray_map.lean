import Cartan.Defs
import Cartan.Lib.FoldedSlabRayCoordinates

namespace Cartan.Spec

/-- The rotated parallel slice descends to a smooth map of log radius, nonzero source matrix, and offset on the open slab. Its value on a matrix of norm r scales the angular part of the corresponding unit ray by r, including at a repeated eigenvalue. -/
def folded_slab_smooth_ray_map : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∃ forward : Cartan.FoldedSlabRayCoordinates.Source → Cartan.AngularCylinder.Point 6, Cartan.FoldedSlabRayCoordinates.RayValues param sectionMap forward ∧ ContDiffOn ℝ Cartan.Round.smoothOrder forward Cartan.FoldedSlabRayCoordinates.domain

end Cartan.Spec
