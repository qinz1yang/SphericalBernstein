import Cartan.Spec.folded_frozen_jet_cap_agreement
import Cartan.Lib.FoldedFrozenCapSource
import Cartan.Lib.FoldedFrozenReadingLocality
import Cartan.Lib.FoldedSixJetSliceChart
import Cartan.Lib.FoldedCapRowCurvatureControl
import Cartan.Lib.FoldedPrescribedIncrementBalance

namespace Cartan.Proof

open Set Filter Function Topology Folded FoldedCenterPreparation SharpContinuation FoldedFrozenJetWindow

theorem folded_frozen_jet_cap_agreement : Cartan.Spec.folded_frozen_jet_cap_agreement := by
  intro moving dim dimension tube
  let param := parameter dim
  have fitted := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  obtain ⟨radius, radiusPos, away⟩ := FoldedFrozenCapSource.exterior_radius tube fitted.radial
  obtain ⟨cutoff, cutoffPos, fine⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  refine ⟨radius, radiusPos, cutoff, cutoffPos, ?_⟩
  intro rows force ready site regular outside
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := fine rows caps (fun band => (ready.1 band).2.2)
  apply FoldedFrozenReadingLocality.readings_eq
  · rw [FoldedFittedCenterHessian.fitted_slice]
    exact FoldedSixJetSliceChart.cap_germ (site := (site 0, site 1)) tube fitted.radial buffer.radial caps
      (away _ outside)
  · have times : ∀ᶠ loc : ℝ × ℝ in 𝓝 (site 0, site 1), radius < |loc.1| :=
      continuousAt_const.eventually_lt (continuous_abs.comp continuous_fst).continuousAt outside
    have labels : ∀ᶠ loc : ℝ × ℝ in 𝓝 (site 0, site 1), loc.2 ∈ Ioo 0 (Real.pi / 6) :=
      continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds regular.1)
    filter_upwards [times, labels] with loc beyond inside
    rw [FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube buffer _ _ inside,
      FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube fitted _ _ inside]
    exact FoldedFrozenCapSource.density_at_feet caps fitted.radial buffer.radial dim loc.1 loc.2
      (away _ beyond)

end Cartan.Proof
