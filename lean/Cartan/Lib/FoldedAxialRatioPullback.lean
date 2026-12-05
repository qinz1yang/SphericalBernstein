import Cartan.Lib.FoldedAxialRatioCompact
import Cartan.Lib.FoldedTubeMeridianDualControl
import Cartan.Lib.FoldedTestPackedPath

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Cartan.FoldedAxialRatioPullback

open Folded FoldedCenterPreparation FoldedSignedAxialSlice FoldedPhysicalParallelCoordinates
open FoldedSignedParallelCoordinates FoldedClosedVolumeRatio FoldedAxialRatioCompact
open FoldedTubeMeridianDualControl FoldedTubeVolumeJets

def parameters (coord : Coords 6) : Parameter := (timeAxis (coord 0),coord 1,coord 2)

attribute [local irreducible] Folded.roundSection Folded.sectionSlice FoldedSignedAxialSlice.signedAngular

set_option maxHeartbeats 1500000 in
theorem reference_bound {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (caps : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ RatioSlopeOn param (roundSection data rows) (Iic 0) bound := by
  obtain ⟨jacBound, nonneg, jacEstimate⟩ := bounded_on tube caps buffer
  obtain ⟨clockBound, one, clockEstimate⟩ := axis_rate_bound positive
  refine ⟨jacBound * clockBound, mul_nonneg nonneg (zero_le_one.trans one), ?_⟩
  intro time nonpos label height inside band
  let coord := BindingCayleyColumns.center time label height
  let site := parameters coord
  let points := sectionSlice (roundSection data rows)
  let model := chart (signedAngular data rows)
  let jac := chartLift (FoldedAngularSpliceAssembly.ratio param (roundSection data rows))
  have mem : site ∈ domain := by
    refine ⟨⟨Real.exp time, ⟨(Real.exp_pos time).le, Real.exp_le_one_iff.mpr nonpos⟩, SignedFocalAreaRadial.compactRadius_exp time⟩,
      Ioo_subset_Icc_self inside, abs_le.mp (band.le.trans ?_)⟩
    norm_num
  obtain ⟨jacSmooth, modelSmooth, _⟩ := regular_on tube caps buffer mem
  have clock := ((FoldedTestPackedPath.axis_smooth.differentiable (by simp)) time).hasDerivAt.comp_hasFDerivAt
    coord (hasFDerivAt_apply (𝕜 := ℝ) 0 coord)
  have parDiff : DifferentiableAt ℝ parameters coord := clock.differentiableAt.prodMk
    ((differentiableAt_apply 1 coord).prodMk (differentiableAt_apply 2 coord))
  let paramsD := fderiv ℝ parameters coord
  let modelD := (fderiv ℝ model site).comp paramsD
  have modelJet : HasFDerivAt (model ∘ parameters) modelD coord :=
    (modelSmooth.differentiableAt (by simp)).hasFDerivAt.comp coord parDiff.hasFDerivAt
  have angularEq : (fun arg : Coords 6 => (model (parameters arg)).2) = spatial points := by
    funext arg
    change parallelSlice (signedAngular data rows) (timeAxis (arg 0)) (arg 1) (arg 2) =
      parallelSlice (sectionSlice (roundSection data rows)) (arg 0) (arg 1) (arg 2)
    rw [parallel_at_square, FoldedInteriorAngularChart.parallel_at_logSquare, timeAxis_sq]
  have angJet := modelJet.snd
  change HasFDerivAt (fun arg : Coords 6 => (model (parameters arg)).2) _ coord at angJet
  rw [angularEq] at angJet
  have first (vec : Coords 6) : (modelD vec).1 = deriv timeAxis time * vec 0 :=
    congrArg (fun lin : Coords 6 →L[ℝ] ℝ => lin vec) (modelJet.fst.unique clock)
  have second (vec : Coords 6) : (modelD vec).2 = fderiv ℝ (spatial points) coord vec :=
    congrArg (fun lin : Coords 6 →L[ℝ] Vec 3 => lin vec) angJet.fderiv.symm
  have agree : jac =ᶠ[𝓝 coord] closedRatio data rows ∘ parameters := by
    have near : ∀ᶠ arg : Coords 6 in 𝓝 coord, arg 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
      (continuous_apply 1).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds inside)
    filter_upwards [near] with arg member
    exact (closedRatio_eq buffer param (arg 0) (arg 1) (arg 2) member).symm
  have jacJet := ((jacSmooth.differentiableAt (by simp)).hasFDerivAt.comp coord parDiff.hasFDerivAt).congr_of_eventuallyEq agree
  change jetLength points param coord (coordinateDeriv jac coord) ≤ jacBound * clockBound
  apply of_directional_bound (mul_nonneg nonneg (zero_le_one.trans one)) jacJet.differentiableAt angJet.differentiableAt
  intro vec
  have estimate := jacEstimate site mem (paramsD vec)
  rw [jacJet.fderiv]
  apply estimate.trans
  change jacBound * ‖modelD vec‖ ≤ jacBound * clockBound * max |(timeRate param time)⁻¹ * vec 0|
    ‖fderiv ℝ (spatial points) coord vec‖
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ nonneg
  rw [Prod.norm_def, first, second, Real.norm_eq_abs, abs_mul]
  apply max_le
  · calc
      |deriv timeAxis time| * |vec 0| ≤ (clockBound * |(timeRate param time)⁻¹|) * |vec 0| :=
        mul_le_mul_of_nonneg_right (clockEstimate time nonpos) (abs_nonneg _)
      _ = clockBound * |(timeRate param time)⁻¹ * vec 0| := by rw [abs_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left ..) (zero_le_one.trans one)
  · exact (le_max_right ..).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (le_max_left ..)) one)

end Cartan.FoldedAxialRatioPullback
