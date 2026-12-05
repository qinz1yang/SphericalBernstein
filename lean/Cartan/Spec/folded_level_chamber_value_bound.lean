import Cartan.Defs
import Cartan.Lib.FoldedSharpTubeLevelChart

namespace Cartan.Spec

/-- The prepared curvature and normal speed gradient bounds give an absolute coefficient bound of 97 for every finite log radius and every open positive label throughout the presentation's offset band. -/
def folded_level_chamber_value_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 → |Cartan.FoldedSharpTubeLevelChart.value points param logq label amplitude| ≤ 97)

end Cartan.Spec
