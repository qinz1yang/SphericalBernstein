import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- The prepared curvature and speed-gradient bounds give an absolute bound of 97 for the meridian tube coefficient throughout the small offset interval. -/
def folded_slab_prepared_tube_level : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ offset : ℝ, |offset| ≤ 1 / 2 ^ 23 → |Cartan.tubeLevel points param ![logq, label, offset, 0, 0, 0]| ≤ 97)

end Cartan.Spec
