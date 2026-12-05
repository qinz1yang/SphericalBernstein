import Cartan.Defs

noncomputable section

open Filter
open scoped Topology

namespace Cartan.PhysicalDistanceGateQuadratic

theorem closed_bound {metrics : ℕ → SqMat 2} {metric : SqMat 2} {jets : ℕ → Coords 2} {jet : Coords 2}
    {offsets : ℕ → ℝ} {offset bound : ℝ} (metricLim : Tendsto metrics atTop (𝓝 metric))
    (jetLim : Tendsto jets atTop (𝓝 jet)) (offsetLim : Tendsto offsets atTop (𝓝 offset))
    (offsetBound : offset ≤ bound) (bounds : ∀ index, quadratic (metrics index)⁻¹ (jets index) + offsets index ≤ bound) :
    quadratic metric⁻¹ jet + offset ≤ bound := by
  by_cases unit : IsUnit metric.det
  · have invLim : Tendsto (fun index => (metrics index)⁻¹) atTop (𝓝 metric⁻¹) :=
      (continuousAt_matrix_inv metric (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ unit.ne_zero)).tendsto.comp metricLim
    have cont : Continuous (fun pair : SqMat 2 × Coords 2 => quadratic pair.1 pair.2) := by
      simp only [quadratic, Matrix.mulVec, dotProduct]
      fun_prop
    exact le_of_tendsto' (((cont.tendsto _).comp (invLim.prodMk_nhds jetLim)).add offsetLim) bounds
  · simpa [Matrix.nonsing_inv_apply_not_isUnit metric unit, quadratic] using offsetBound

end Cartan.PhysicalDistanceGateQuadratic
