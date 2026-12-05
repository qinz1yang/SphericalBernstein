import Cartan.Lib.PhysicalAreaVariationRealization
import Cartan.Lib.ChamberMixedIntegralDerivative
import Cartan.Lib.PhysicalDistanceEnergyIntegration
import Cartan.Proof.cartan_physical_distance_fiber_coordinates
import Cartan.Proof.cartan_parallel_area_gated_fiber_estimates

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cartan.PhysicalMixedGraphAreaRate

open PhysicalDistanceHomotopy PhysicalDistanceMassForms PhysicalChamberForms PhysicalTrialQuadrature
open PhysicalSignedChamberIndex PhysicalChamberEndpointEstimate PhysicalAreaVariationRealization

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

set_option maxHeartbeats 1200000 in
theorem endpoint_variation (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (model : FiberModel dim) (agrees : ModelAgrees model center)
    (height : SignedHeight dim center) (gate : Gate dim center height.val (1 / 2000))
    (direction test : SignedHeight dim center) :
    let hess := fiberHessian model height (restrict dim center direction) (restrict dim center test)
    Integrable hess rectangle ∧ HasDerivAt
      (fun step : ℝ => firstArea dim center (height.val + step • direction.val) test.val)
      (calibration dim * PhysicalTrialQuadrature.integral hess) 0 := by
  intro hess
  let data := fun (field : SignedHeight dim center) (point : ℝ × ℝ) => model.jet center field.val point.1 point.2
  let curv := fun point : ℝ × ℝ => model.curv point.1 point.2
  let weight := fun point : ℝ × ℝ => (geometry dim center point.1 point.2).density
  let valAt := fun outer inner point => ShortParallelAreaVariations.density (weight point) (curv point)
    (data height point) (data direction point) (data test point) outer inner
  let flux := fun outer inner point => ShortParallelAreaVariations.flux (weight point) (curv point)
    (data height point) (data direction point) (data test point) outer inner
  let mixed := fun outer point => ShortParallelAreaVariations.mixed (weight point) (curv point)
    (data height point) (data direction point) (data test point) outer
  let combined := fun outer inner : ℝ => height + outer • direction + inner • test
  obtain ⟨bh, bhPos, heightBound⟩ := PhysicalModelJetBounds.uniform_model_jet tube model agrees height
  obtain ⟨bd, bdPos, directionBound⟩ := PhysicalModelJetBounds.uniform_model_jet tube model agrees direction
  obtain ⟨bt, btPos, testBound⟩ := PhysicalModelJetBounds.uniform_model_jet tube model agrees test
  let cap := 1 + bh + bd + bt
  have capOne : 1 ≤ cap := by dsimp only [cap]; linarith
  have capPos : 0 < cap := zero_lt_one.trans_le capOne
  let radius := 1 / (1000000 * cap)
  let window := Ioo (-radius) radius
  have radiusPos : 0 < radius := by dsimp [radius]; positivity
  have atZero : window ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr radiusPos) radiusPos
  have amp {step : ℝ} (inside : step ∈ window) : |step| ≤ 1 / (1000000 * cap) :=
    (abs_lt.mpr inside).le
  have ranges (point : ℝ × ℝ) (member : point ∈ chamber) :
      ‖data height point‖ ≤ cap ∧ ‖data direction point‖ ≤ cap ∧ ‖data test point‖ ≤ cap := by
    exact ⟨(heightBound _ member).trans (by dsimp [cap]; linarith),
      (directionBound _ member).trans (by dsimp [cap]; linarith), (testBound _ member).trans (by dsimp [cap]; linarith)⟩
  have shortCombined (outer inner : ℝ) (ho : outer ∈ window) (hi : inner ∈ window) (point : ℝ × ℝ)
      (member : point ∈ chamber) : |(ShortParallelAreaVariations.line (data height point) (data direction point)
        (data test point) outer inner).1| ≤ 1 / 100000 := by
    obtain ⟨baseB, dirB, testB⟩ := ranges point member
    exact (ShortParallelAreaVariations.affine_bounds capOne baseB dirB testB (height_short tube model height gate member)
      (amp ho) (amp hi)).1
  have realized (outer inner : ℝ) (ho : outer ∈ window) (hi : inner ∈ window) :
      actual dim center (combined outer inner).val =ᵐ[rectangle] valAt outer inner := by
    filter_upwards [ae_interior] with point member
    have linear := affine_jet tube model height direction test outer inner member
    have short := shortCombined outer inner ho hi point member
    change |(ShortParallelAreaVariations.line _ _ _ _ _).1| ≤ _ at short
    rw [← linear] at short
    have graph := ((agrees _ _ member).2.2.2 (combined outer inner) short).1
    exact graph.trans (congrArg (fun input => weight point * areaRatio (curv point) input) linear)
  obtain ⟨upper, upperPos, massB⟩ := PhysicalDistanceEnergyIntegration.density_bounds dim_ge bounds
  obtain ⟨bound, uniform⟩ := ShortParallelAreaVariations.eval_bounds (size := dim + 4) cap upper capOne upperPos
  have calculus := ChamberMixedIntegralDerivative.mixed_rate (measure := rectangle) atZero valAt flux mixed bound
    (fun outer ho inner hi => (actual_integrable tube bounds (combined outer inner)).aestronglyMeasurable.congr
      (realized outer inner ho hi))
    (ae_interior.mono fun point member outer ho inner hi => uniform _ _ _ _ _
      (by rw [abs_of_nonneg (massB _ _ member).1]; exact (massB _ _ member).2)
      (curvature_bound agrees bounds member) (ranges point member).1 (ranges point member).2.1
      (ranges point member).2.2 (height_short tube model height gate member) outer inner (amp ho) (amp hi))
    (ae_interior.mono fun point member outer ho inner hi => ShortParallelAreaVariations.rates _ _ _ _ _ outer inner
      (curvature_bound agrees bounds member) (shortCombined outer inner ho hi point member))
    (ae_interior.mono fun point member outer ho => ShortParallelAreaVariations.mixed_rate _ _ _ _ _ outer
      (curvature_bound agrees bounds member) (shortCombined outer 0 ho (mem_of_mem_nhds atZero) point member))
  have hessEq : mixed 0 =ᵐ[rectangle] hess := by
    filter_upwards [ae_interior] with point member
    simp only [hess, fiberHessian, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      restricted_jet model _ member]
    simp [mixed, ShortParallelAreaVariations.mixed, ShortParallelAreaVariations.line, ShortParallelDensityCompactBounds.second,
      weight, curv, data]
  refine ⟨calculus.2.1.congr hessEq, ?_⟩
  apply ((calculus.2.2.const_mul (calibration dim)).congr_deriv (congrArg (calibration dim * ·)
    (integral_congr_ae hessEq))).congr_of_eventuallyEq
  filter_upwards [atZero] with outer ho
  apply HasDerivAt.deriv
  apply ((calculus.1 outer ho).const_mul (calibration dim)).congr_of_eventuallyEq
  filter_upwards [atZero] with inner hi
  exact (actual_area tube bounds (combined outer inner)).trans (congrArg (calibration dim * ·)
    (integral_congr_ae (realized outer inner ho hi)))

theorem kernel_of_test_realization (small : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (realized : ∀ test : tests, test.val ∈ Fields dim center)
    (cap : Spectral.IndexAtMost (form dim center (65 / 63) 0) 2)
    (trial : Spectral.HasNegativePlane (form dim center (63 / 65) 0) 2)
    (height : Height dim) (signed : SignedC2 dim center height) (gate : Gate dim center height (1 / 2000)) :
    TrivialKernel dim center height := by
  obtain ⟨model, agrees⟩ := Proof.cartan_physical_distance_fiber_coordinates dim center normal small tube bounds
  have est := Proof.cartan_parallel_area_gated_fiber_estimates (dim + 4) (by omega)
  have dim_ge : 2 ≤ dim := by omega
  let base : SignedHeight dim center := ⟨height, signed⟩
  have rate := endpoint_variation dim_ge tube bounds model agrees base gate
  apply PhysicalEndpointSecondVariation.kernel_of_fiber_second_variation tube model dim_ge bounds agrees est base gate cap trial realized
  · intro left right
    obtain ⟨direction, dirEq⟩ := left.property
    obtain ⟨test, testEq⟩ := right.property
    rw [← show restrict dim center direction = left from Subtype.ext dirEq,
      ← show restrict dim center test = right from Subtype.ext testEq]
    exact (rate direction test).1
  · exact fun direction test => (rate direction test).2

end Cartan.PhysicalMixedGraphAreaRate
