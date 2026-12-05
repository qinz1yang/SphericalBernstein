import Cartan.Lib.PhysicalDistanceAreaVariation
import Cartan.Lib.PhysicalDistanceJetBounds
import Cartan.Lib.BoundedFirstVariationLimit

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceJetVariation

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalDistanceSectionJet PhysicalDistanceJetBounds

def insideTube (dim : ℕ) (center : PhysicalCenter) (height : Height dim) : Prop :=
  ∀ pair ∈ chamber, |sectionHeight dim center height pair.1 pair.2| ≤ 1 / 1024

theorem inside_of_height_bound {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim}
    (bound : ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center), 160 * |height point| ≤ 1 / 2000) :
    insideTube dim center height := by
  intro pair member
  have estimate := bound _ (sample_mem tube member)
  change |height (Polar.sectionPoint dim (physicalPoint center pair.1 pair.2))| ≤ 1 / 1024
  linarith

theorem nonzero_at_slab_height {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (regular : ContDiff ℝ 2 height) {pair : ℝ × ℝ} (member : pair ∈ chamber)
    (short : |sectionHeight dim center height pair.1 pair.2| ≤ 1 / 1024) : areaVector (stateAt dim center height pair) ≠ 0 := by
  have positive := Real.sqrt_pos.mpr (PhysicalDistanceMeridianRank.displaced_metric_posDef tube bounds regular member short).det_pos
  rw [PhysicalVariationMeridian.sqrt_metric_det, tangent_eq tube regular member, tangent_eq tube regular member] at positive
  exact norm_pos_iff.mp positive

theorem nonzero_vector {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (regular : ContDiff ℝ 2 height) (inside : insideTube dim center height)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) : areaVector (stateAt dim center height pair) ≠ 0 :=
  nonzero_at_slab_height tube bounds regular member (inside pair member)

def testDirection (dim : ℕ) (center : PhysicalCenter) (test : Height dim) (pair : ℝ × ℝ) : State :=
  (0, heightJet dim center test pair)

def pairing (dim : ℕ) (center : PhysicalCenter) (height test : Height dim) : ℝ :=
  calibration dim * ∫ pair in chamber, fderiv ℝ (density dim) (stateAt dim center height pair) (testDirection dim center test pair)

private theorem line_derivative {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (base direction : Space) : HasDerivAt (fun step : ℝ => base + step • direction) direction 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add base)

theorem graphArea_variation {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height test : Height dim} (regular : ContDiff ℝ 2 height) (testReg : ContDiff ℝ 2 test) (inside : insideTube dim center height) :
    HasDerivAt (fun step : ℝ => graphArea dim center (height + step • test)) (pairing dim center height test) 0 := by
  have derivative := PhysicalDistanceAreaVariation.graphArea_hasDerivAt tube regular testReg
    (fun pair member => PhysicalDistanceMeridianRank.displaced_metric_posDef tube bounds regular member (inside pair member))
  apply derivative.congr_deriv
  unfold pairing
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) PhysicalTrialQuadrature.chamber_measurable] with pair member
  let state := stateAt dim center height pair
  let direct := testDirection dim center test pair
  have line := line_derivative state direct
  have smooth := (density_contDiffAt dim (nonzero_vector tube bounds regular inside member)).differentiableAt (by decide)
  have start : state = state + (0 : ℝ) • direct := by rw [zero_smul, add_zero]
  have calcDeriv := smooth.hasFDerivAt.comp_hasDerivAt_of_eq 0 line start
  have equality (step : ℝ) : PhysicalDistanceAreaVariation.variationDensity dim center height test step pair =
      density dim (state + step • direct) := by
    unfold PhysicalDistanceAreaVariation.variationDensity
    rw [PhysicalDistanceSectionJet.density_eq (height := height + step • test) tube (regular.add (testReg.const_smul step)) member,
      state_variation tube regular testReg member]
    rfl
  rw [show (fun step => PhysicalDistanceAreaVariation.variationDensity dim center height test step pair) =
    (fun step => density dim (state + step • direct)) from funext equality]
  exact calcDeriv.deriv

theorem pairing_tendsto {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {heights : ℕ → Height dim} {limit test : Height dim} (regular : ∀ index, ContDiff ℝ 2 (heights index))
    (limitReg : ContDiff ℝ 2 limit) (testReg : ContDiff ℝ 2 test) (inside : insideTube dim center limit)
    (converge : TendstoUniformlyOn (fun index => heightJet dim center (heights index))
      (heightJet dim center limit) atTop chamber) :
    Tendsto (fun index => pairing dim center (heights index) test) atTop (𝓝 (pairing dim center limit test)) := by
  let states := fun index => stateAt dim center (heights index)
  let last := stateAt dim center limit
  let direct := testDirection dim center test
  have aeMem : ∀ᵐ pair ∂chamberMeasure, pair ∈ chamber := ae_restrict_mem PhysicalTrialQuadrature.chamber_measurable
  obtain ⟨_, lastBound, boundLast⟩ := state_measurable_bounded tube limitReg
  obtain ⟨testMeas, testBound, boundTest⟩ := state_measurable_bounded tube testReg
  have measDir : AEMeasurable direct chamberMeasure := aemeasurable_const.prodMk testMeas.snd
  have near := Metric.tendstoUniformlyOn_iff.mp converge 1 zero_lt_one
  have bounded : ∀ᶠ index in atTop, ∀ᵐ pair ∂chamberMeasure, ‖states index pair‖ ≤ lastBound + 1 := by
    filter_upwards [near] with index est
    filter_upwards [aeMem] with pair member
    have distBound : dist (last pair) (states index pair) < 1 := by
      simpa [last, states, stateAt, Prod.dist_eq] using est pair member
    have triangle := dist_triangle (states index pair) (last pair) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (states index pair)] at triangle
    exact triangle.trans (by linarith [boundLast pair member])
  have boundDir : ∀ᵐ pair ∂chamberMeasure, ‖direct pair‖ ≤ testBound := by
    filter_upwards [aeMem] with pair member
    exact (show ‖direct pair‖ ≤ ‖stateAt dim center test pair‖ by simp [direct, testDirection, stateAt, Prod.norm_def]).trans (boundTest pair member)
  have pointwise : ∀ᵐ pair ∂chamberMeasure, Tendsto (fun index => states index pair) atTop (𝓝 (last pair)) :=
    aeMem.mono fun pair member => tendsto_const_nhds.prodMk_nhds (converge.tendsto_at member)
  have diff := BoundedFirstVariationLimit.tendsto_integral_fderiv (density_locallyLipschitz dim)
    (fun index => (state_measurable_bounded tube (regular index)).1) measDir bounded boundDir pointwise
    (aeMem.mono fun pair member => density_contDiffAt dim (nonzero_vector tube bounds limitReg inside member))
  exact tendsto_const_nhds.mul diff

end Cartan.PhysicalDistanceJetVariation
