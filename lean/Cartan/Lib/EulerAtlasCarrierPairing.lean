import Cartan.Lib.EulerPatchCarrierIntegral
import Cartan.Lib.EulerCutoffTest
import Cartan.Lib.EulerAtlasTestPartition
import Cartan.Lib.EulerChartWeakDensity

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

namespace Cartan.EulerAtlasCarrierPairing

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
  PhysicalSignedTube PhysicalEulerAtlas EulerPatchCarrierIntegral EulerChartWeakDensity

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (tube : SignedTube dim center normal) (patch : Patch (dim + 4) (dim + 6) (centerSet dim center))
  (atlas : Atlas (dim + 4) (dim + 6) (centerSet dim center)) (time : ℝ) {height : Height dim}
  (regular : ContDiff ℝ 2 height) (short : inTube dim center height)

abbrev mass (dim : ℕ) (center : PhysicalCenter) : Measure (Vec (dim + 6)) :=
  (μH[((dim + 4 : ℕ) : ℝ)] : Measure (Vec (dim + 6))).restrict (centerSet dim center)

include tube in
theorem mass_finite : IsFiniteMeasure (mass dim center) := by
  apply isFiniteMeasure_restrict.mpr
  have finite := SchauderShortGraphMass.mass_finite tube (height := 0) contDiff_const
  have atZero : SchauderShortGraphMass.displaced normal 0 = id := by
    funext point
    simp [SchauderShortGraphMass.displaced, Round.normalPoint]
  rw [atZero, image_id] at finite
  exact finite.ne

include tube in
theorem integrable_center {field : Height dim} (continuous : Continuous field) :
    Integrable field (mass dim center) := by
  have compact := SchauderShortGraphMass.center_compact tube
  exact continuous.continuousOn.integrableOn_of_subset_isCompact compact compact.measurableSet Subset.rfl
    (isFiniteMeasure_restrict.mp (mass_finite tube))

def piece (normal : Vec (dim + 6) → Vec (dim + 6)) (height : Height dim) (point : Vec (dim + 6)) :=
  patch.cutoff point * chartValue patch.chart normal time (height ∘ patch.chart) (coord patch point)

include tube regular short in
theorem piece_continuous : Continuous (piece patch time normal height) := by
  apply continuous_iff_continuousAt.mpr
  intro point
  by_cases member : point ∈ tsupport patch.cutoff
  · have inside : coord patch point ∈ domain (dim + 4) :=
      Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (patch.cutoffInside _ member)
    have jacCont := PatchHausdorffArea.continuous_normDet.continuousAt.comp
      ((chart_regular patch inside).continuousAt_fderiv (by decide))
    have chartCont : ContinuousAt (chartValue patch.chart normal time (height ∘ patch.chart)) (coord patch point) := by
      have quotient := ((numerator_cont patch time tube regular short).continuousAt (Metric.isOpen_ball.mem_nhds inside)).div
        jacCont (jac_pos patch inside).ne'
      apply quotient.congr
      exact Eventually.of_forall fun site => by simp only [chartValue, numerator, center_density]; rfl
    exact patch.cutoffRegular.continuous.continuousAt.mul (chartCont.comp (coord_smooth patch).continuous.continuousAt)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with site hz
    simp [piece, show patch.cutoff site = 0 from hz]

include tube regular short in
theorem field_continuous : Continuous (field atlas normal time height) :=
  continuous_finsetSum _ fun index _ => piece_continuous tube (atlas.patch index) time regular short

include tube regular short in
theorem piece_pairing (test : Height dim) (testReg : ContDiff ℝ 2 test) :
    (∫ point, piece patch time normal height point * test point ∂mass dim center) =
      (PatchHausdorffArea.normalization (dim + 4) : ℝ) *
        (fullFirstArea dim center normal height (fun point => patch.cutoff point * test point) -
        (1 - time) * fullFirstArea dim center normal 0 (fun point => patch.cutoff point * test point)) := by
  let ext := fun point => patch.cutoff point * test point
  have extReg : ContDiff ℝ 2 ext := (patch.cutoffRegular.of_le (by decide)).mul testReg
  obtain ⟨localTest, localReg, compactTest, inside, liftTest⟩ := EulerCutoffTest.localized_test patch test testReg
  change (∫ point in centerSet dim center, piece patch time normal height point * test point ∂μH[((dim + 4 : ℕ) : ℝ)]) = _
  rw [carrier_integral patch (weight := fun point => piece patch time normal height point * test point)
    (SchauderShortGraphMass.center_compact tube).measurableSet
    ((piece_continuous tube patch time regular short).mul testReg.continuous) (by
      intro point hc outside
      have hz : patch.cutoff point = 0 := by
        by_contra active
        have mem := subset_tsupport _ active
        exact outside ⟨_, Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) (patch.cutoffInside _ mem), patch.recovers _ hc mem⟩
      simp [piece, hz]),
    ← tested_numerator patch time tube regular short localReg compactTest inside extReg liftTest]
  congr 1
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro site hs
  have value : chartValue patch.chart normal time (height ∘ patch.chart) site =
      numerator (normal := normal) patch time height site / (fderiv ℝ patch.chart site).normDet := by
    unfold chartValue numerator
    rw [center_density]
  simp only [piece, coord, patch.leftInverse site (domain_subset hs), value, ← liftTest.1 hs, Function.comp_apply]
  field_simp [(jac_pos patch hs).ne']

include tube regular short in
theorem field_pairing (test : Height dim) (testReg : ContDiff ℝ 2 test) :
    (∫ point, field atlas normal time height point * test point ∂mass dim center) =
      (PatchHausdorffArea.normalization (dim + 4) : ℝ) *
        (fullFirstArea dim center normal height test - (1 - time) * fullFirstArea dim center normal 0 test) := by
  have zeroShort : inTube dim center 0 := fun _ _ => by norm_num
  change (∫ point, (∑ index, piece (atlas.patch index) time normal height point) * test point ∂mass dim center) = _
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (f := fun index point => piece (atlas.patch index) time normal height point * test point)
    (fun index _ => integrable_center tube
    ((piece_continuous tube (atlas.patch index) time regular short).mul testReg.continuous))]
  simp_rw [piece_pairing tube _ time regular short test testReg]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    EulerAtlasTestPartition.partition_variation tube atlas regular short test testReg,
    EulerAtlasTestPartition.partition_variation tube atlas (height := 0) contDiff_const zeroShort test testReg]

end Cartan.EulerAtlasCarrierPairing
