import Cartan.Spec.folded_volume_ratio_compact_derivative
import Cartan.Spec.folded_frozen_active_cometric_window
import Cartan.Spec.folded_compact_meridian_curvature_first_jet
import Cartan.Spec.folded_compact_regular_orbit_curvature_jets
import Cartan.Spec.folded_compact_wall_orbit_curvature_jet
import Cartan.Spec.folded_parallel_ratio_product_derivative_bound
import Cartan.Spec.folded_active_cometric_jet_length_bound

namespace Cartan.Glue

open Folded FoldedCompactCurvatureJets FoldedFrozenJetWindow FoldedTubeVolumeJets SharpContinuation

attribute [local irreducible] roundSection sectionSlice measureSlice tubeMetric activeCometric coordinateDeriv

theorem folded_volume_ratio_compact_derivative :
    Spec.folded_frozen_active_cometric_window → Spec.folded_compact_meridian_curvature_first_jet →
    Spec.folded_compact_regular_orbit_curvature_jets → Spec.folded_compact_wall_orbit_curvature_jet →
    Spec.folded_parallel_ratio_product_derivative_bound → Spec.folded_active_cometric_jet_length_bound →
    Spec.folded_volume_ratio_compact_derivative := by
  intro cometric meridian regularOrbit wallOrbit productBound contract moving dim dimension param tube left right
  let radius := 1 + |left| + |right|
  have radiusPos : 0 < radius := by dsimp [radius]; positivity
  obtain ⟨⟨fittedBound, fittedAt⟩, metricFine⟩ := cometric moving dim dimension tube radius radiusPos
  obtain ⟨merBound, merNonneg, merFine⟩ := meridian moving dim dimension tube radius radiusPos
  obtain ⟨regBound, _, regFine⟩ := regularOrbit moving dim dimension tube radius radiusPos
  obtain ⟨wallBound, _, wallFine⟩ := wallOrbit moving dim dimension tube radius radiusPos
  let curvatureBound := max merBound (max regBound wallBound)
  have merLe : merBound ≤ curvatureBound := le_max_left ..
  have regLe : regBound ≤ curvatureBound := (le_max_left regBound wallBound).trans (le_max_right ..)
  have wallLe : wallBound ≤ curvatureBound := (le_max_right regBound wallBound).trans (le_max_right ..)
  have curvatureNonneg := merNonneg.trans merLe
  let derivativeBound := 4 * (1 + curvatureBound) ^ 3 * (1 + 2 * curvatureBound)
  let metricBound := 1 + |fittedBound|
  have derivativeNonneg : 0 ≤ derivativeBound := by dsimp [derivativeBound]; positivity
  have metricNonneg : 0 ≤ metricBound := by dsimp [metricBound]; positivity
  obtain ⟨cutoff, cutPos, atCut⟩ := (metricFine 1 zero_lt_one).and (merFine.and (regFine.and wallFine))
  refine ⟨3 * Real.sqrt metricBound * derivativeBound, by positivity, cutoff, cutPos, ?_⟩
  intro rows force prepared logq inTime label angle inLabel inAngle
  obtain ⟨metricAt, merAt, regAt, wallAt⟩ := atCut rows force prepared
  let sectionMap := roundSection moving rows
  let site : Coords 3 := ![logq, label, angle]
  have inWindow : site ∈ window radius := by
    refine ⟨?_, inLabel, inAngle⟩
    change |logq| ≤ 1 + |left| + |right|
    exact abs_le.mpr ⟨by linarith only [inTime.1, neg_abs_le left, abs_nonneg right],
      by linarith only [inTime.2, le_abs_self right, abs_nonneg left]⟩
  let actual := activeCometric param sectionMap site
  let fitted := activeCometric param (fittedSection moving dim) site
  have metricEstimate : ‖actual‖ ≤ metricBound := calc
    ‖actual‖ = ‖(actual - fitted) + fitted‖ := by rw [sub_add_cancel]
    _ ≤ ‖actual - fitted‖ + ‖fitted‖ := norm_add_le _ _
    _ ≤ 1 + fittedBound := add_le_add (metricAt site inWindow) (fittedAt site inWindow)
    _ ≤ metricBound := add_le_add (le_refl 1) (le_abs_self fittedBound)
  have jets : ∀ index : Fin 4, FirstJetBoundAt (curvature param sectionMap index) site curvatureBound := by
    refine Fin.cases ((merAt site inWindow).mono merLe) (fun index => ?_)
    by_cases wall : index = 2
    · subst index
      exact (wallAt site inWindow).mono wallLe
    · exact (regAt site inWindow index wall).mono regLe
  exact contract param sectionMap (FoldedAngularSpliceAssembly.ratio param sectionMap) site metricBound
    derivativeBound metricNonneg derivativeNonneg metricEstimate
    (productBound (curvature param sectionMap) site curvatureBound curvatureNonneg jets)

end Cartan.Glue
