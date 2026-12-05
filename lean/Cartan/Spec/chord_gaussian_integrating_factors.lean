import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- Two scalar integrating factors propagate the weighted moment forwards from its right limit and bound the constant-density moment at the smaller time by its value at the larger time. This gives the explicit two-scale squared bound. -/
def chord_gaussian_integrating_factors : Prop :=
  ∀ (half : ℕ) (value trace mass area loss drift curvature small large : ℝ) (weighted unit : ℝ → ℝ), 0 < small → small ≤ large → Cartan.PhysicalChordGauge.MomentBounds half value trace mass area weighted unit → Cartan.PhysicalChordGauge.LowerRate weighted (curvature / 4 + loss) (drift * Real.sqrt half) → Cartan.PhysicalChordGauge.LowerRate unit (curvature / 4) 0 → value ≤ Cartan.PhysicalChordGauge.envelope half loss drift curvature small large trace mass area

end Cartan.Spec
