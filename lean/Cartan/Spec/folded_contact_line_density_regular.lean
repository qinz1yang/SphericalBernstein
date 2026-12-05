import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedChamberAreaPath

namespace Cartan.Spec

/-- The contact density along a chamber test is jointly twice continuously differentiable in amplitude and chamber coordinates at zero amplitude on its support. -/
def folded_contact_line_density_regular : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |height logq label| ≤ 1 / 2 ^ 23) → ∀ (test : Cartan.Folded.chamberTests) (site : ℝ × ℝ), site ∈ tsupport test.val → ContDiffAt ℝ 2 (Function.uncurry (Cartan.FoldedChamberAreaPath.lineDensity param sectionMap height test)) ((0 : ℝ), site)

end Cartan.Spec
