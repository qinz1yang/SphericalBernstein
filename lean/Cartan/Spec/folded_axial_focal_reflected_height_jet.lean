import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- For a solution in the closed gate, the continuous height reflected in the signed radius and the signed distance from the focal wall is twice continuously differentiable at every possible contact site, including the corner. -/
def folded_axial_focal_reflected_height_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ value : ℝ × ℝ → ℝ, Cartan.FoldedAxialBarrierContact.ExtendsHeight height value → ∀ site ∈ Cartan.AxialFocalWeightedEuler.sites, ContDiffAt ℝ 2 (Cartan.AxialFocalWeightedEuler.reflected value) (Cartan.AxialFocalWeightedEuler.coordinates site))

end Cartan.Spec
