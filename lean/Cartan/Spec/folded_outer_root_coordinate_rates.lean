import Cartan.Defs
import Cartan.Lib.FoldedOuterRootCalculus

namespace Cartan.Spec

/-- For a smooth simple root on the open positive chamber, the logarithmic time derivative is exp(logq) times the radial implicit quotient and the label derivative is the label quotient. -/
def folded_outer_root_coordinate_rates : Prop :=
  ∀ (zone : Set ℝ) (domain : Set Cartan.FoldedOuterRootCalculus.Point) (equation : Cartan.FoldedOuterRootCalculus.Point → ℝ) (field : Cartan.Field ℝ), IsOpen zone → IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder equation domain → ContDiffOn ℝ Cartan.Round.smoothOrder (Function.uncurry field) (Set.prod zone (Set.Ioo (0 : ℝ) (Real.pi / 6))) → Cartan.FoldedOuterRootCalculus.SimpleRootOn zone (Set.Ioo (0 : ℝ) (Real.pi / 6)) field domain equation → ∀ logq ∈ zone, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), let point := Cartan.FoldedOuterRootCalculus.site logq label (field logq label); Cartan.derivAxis 0 field logq label = Real.exp logq * Cartan.FoldedOuterRootCalculus.rootSlope equation point 0 ∧ Cartan.derivAxis 1 field logq label = Cartan.FoldedOuterRootCalculus.rootSlope equation point 1

end Cartan.Spec
