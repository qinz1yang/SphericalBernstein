import Cartan.Spec.folded_sharp_prepared_cayley_compact_scalar_errors
import Cartan.Spec.folded_frozen_active_cometric_window
import Cartan.Spec.folded_cayley_source_hemisphere_differential
import Cartan.Spec.folded_cayley_six_jet_hemisphere_metric_germ
import Cartan.Spec.height_third_contraction_metric_family_continuity
import Cartan.Spec.height_third_contraction_coordinate_pullback
import Cartan.Spec.folded_six_jet_local_readings_compact_transfer
import Cartan.Lib.FoldedFittedCenterHessian

noncomputable section

open Set Filter Topology

namespace Cartan.Glue

open FoldedCayleyMatrixScalarChart FoldedFrozenJetWindow FoldedSharpDistanceCharts

private theorem third_local_reading (chartDiff : Spec.folded_cayley_source_hemisphere_differential)
    (familyCont : Spec.height_third_contraction_metric_family_continuity)
    (pull : Spec.height_third_contraction_coordinate_pullback) {moving : MovingData} {param : ℝ}
    {site : Coords 3} {family : FoldedSixJetRowChart.Parameter → MetricField}
    (model : MetricModel moving param site family) :
    LocalReading moving param (fun sectionMap pos => heightThirdSq (sectionMetric param sectionMap) (atSample pos)) site := by
  let place := fun arg : FoldedSixJetRowChart.Parameter × Coords 3 => (arg.1, sourceChart (atSample arg.2))
  have insert : Continuous (fun pos : Coords 3 => atSample pos) := by
    unfold atSample BindingMeridianBlockAlgebra.extend
    fun_prop
  have spatial : ContinuousAt (fun pos : Coords 3 => sourceChart (atSample pos)) site :=
    (chartDiff site).1.continuousAt.comp (f := fun pos : Coords 3 => atSample pos) insert.continuousAt
  have sampleProjection : ContinuousAt (Prod.snd : FoldedSixJetRowChart.Parameter × Coords 3 → Coords 3)
      (0, site) := continuousAt_snd
  have rowProjection : ContinuousAt (Prod.fst : FoldedSixJetRowChart.Parameter × Coords 3 → _)
      (0, site) := continuousAt_fst
  have spatialJoint := spatial.comp sampleProjection
  have placed : ContinuousAt place (0, site) := rowProjection.prodMk spatialJoint
  let read := fun arg : FoldedSixJetRowChart.Parameter × Coords 6 => heightThirdSq (family arg.1) arg.2
  have readCont : ContinuousAt read (place (0, site)) := familyCont _ family 0 _ model.joint model.positive
  refine ⟨read ∘ place, readCont.comp (f := place) placed, ?_⟩
  filter_upwards [model.represents] with arg represents buffer regular
  obtain ⟨smooth, positive, metricGerm⟩ := represents buffer regular
  exact (pull _ _ sourceChart _ (chartDiff arg.2).1 ((chartDiff arg.2).2 regular)
    (Eventually.of_forall fun _ => rfl) smooth positive metricGerm).symm

theorem folded_sharp_prepared_cayley_compact_scalar_errors :
    Spec.folded_frozen_active_cometric_window →
    Spec.folded_cayley_source_hemisphere_differential →
    Spec.folded_cayley_six_jet_hemisphere_metric_germ →
    Spec.height_third_contraction_metric_family_continuity →
    Spec.height_third_contraction_coordinate_pullback →
    Spec.folded_six_jet_local_readings_compact_transfer →
    Spec.folded_sharp_prepared_cayley_compact_scalar_errors := by
  intro active chartDiff models familyCont pull transfer moving dim dimension param tube window compact error positive
  obtain ⟨radius, radiusPos, cover⟩ := compact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  have cometric := (active moving dim dimension tube radius radiusPos).2 error positive
  let third := fun sectionMap pos => heightThirdSq (sectionMetric param sectionMap) (atSample pos)
  have thirdFine := transfer moving dim dimension tube third (fun site closed => by
    obtain ⟨family, model⟩ := models moving dim dimension tube site closed
    exact third_local_reading chartDiff familyCont pull model) window compact error positive
  obtain ⟨cutoff, cutoffPos, estimates⟩ := cometric.and thirdFine
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready prepared fitted logq label amplitude inWindow inLabel small coord
  let site : Coords 3 := ![logq, label, amplitude]
  have regular : Regular site := ⟨inLabel, small⟩
  have radial : |site 0| ≤ radius := by simpa [site, Metric.mem_closedBall, Real.dist_eq] using cover inWindow
  obtain ⟨blockBound, thirdBound⟩ := estimates rows force ready
  let difference := activeCometric param (Folded.roundSection moving rows) site -
    activeCometric param (fittedSection moving dim) site
  have atHeight := (norm_le_pi_norm (difference (2 : Fin 3)) (2 : Fin 3)).trans
    ((norm_le_pi_norm difference (2 : Fin 3)).trans (blockBound site ⟨radial, regular⟩))
  have atThird := thirdBound site inWindow regular
  change |(prepared coord)⁻¹ 2 2 - (sectionMetric param (fittedSection moving dim) coord)⁻¹ 2 2| ≤ error at atHeight
  change |heightThirdSq prepared coord - heightThirdSq (sectionMetric param (fittedSection moving dim)) coord| ≤ error at atThird
  simpa only [sectionMetric, fittedSection, FoldedFittedCenterHessian.fitted_slice] using And.intro atHeight atThird

end Cartan.Glue
