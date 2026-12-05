import Cartan.Defs
import Cartan.Lib.AxialTraceCharts

namespace Cartan.Spec

/-- Contracting the rescaled source second form with the inverse of the explicit meridian metric gives the source mean with the stated bending correction and length factor. -/
def axial_meridian_rank_one_contraction : Prop :=
  ∀ (scale : ℝ), 0 < scale → scale ≤ 1 → ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7) (source : Cartan.Round.Patch 5 7), source.At (Cartan.Round.inSpace surface) point → ∀ normal : Cartan.Round.Space 7, Cartan.Round.NormalAt source normal → let component := Cartan.Round.axial normal; let length := Cartan.Axial.dilationLength scale (Cartan.Round.axial point); let normalLen := Cartan.Axial.normalLength scale component; Matrix.trace ((Cartan.AxialTraceCharts.meridianMetric scale source)⁻¹ * ((1 / (length * normalLen)) • Cartan.Round.secondForm source.chart source.base normal)) = length / normalLen * (Cartan.Round.mean source.chart source.base normal - (1 - scale) / (1 - (1 - scale) * component ^ 2) * Cartan.Axial.bending source normal)

end Cartan.Spec
