import Cartan.Lib.UnitCylinderChartCometric

open Filter Function Topology

namespace Cartan.FoldedVolumeForceJetCalculus

theorem balance_of_germ {err jac sampled frozen : Coords 6 → ℝ} {coord : Coords 6}
    (agree : err =ᶠ[𝓝 coord] fun pos => jac pos * (sampled pos - frozen pos))
    (jacDiff : DifferentiableAt ℝ jac coord) (sampleDiff : DifferentiableAt ℝ sampled coord)
    (frozenDiff : DifferentiableAt ℝ frozen coord) :
    coordinateDeriv err coord = jac coord • (coordinateDeriv sampled coord - coordinateDeriv frozen coord) +
      (sampled coord - frozen coord) • coordinateDeriv jac coord := by
  funext index
  have line : Tendsto (update coord index) (𝓝 (coord index)) (𝓝 coord) := by
    simpa only [update_eq_self] using (hasDerivAt_update coord index (coord index)).continuousAt.tendsto
  have rate := (UnitCylinderChartCometric.line_rate jacDiff index).mul
    ((UnitCylinderChartCometric.line_rate sampleDiff index).sub (UnitCylinderChartCometric.line_rate frozenDiff index))
  calc
    coordinateDeriv err coord index = _ := (rate.congr_of_eventuallyEq (agree.comp_tendsto line)).deriv
    _ = _ := by simp only [update_eq_self, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

end Cartan.FoldedVolumeForceJetCalculus
