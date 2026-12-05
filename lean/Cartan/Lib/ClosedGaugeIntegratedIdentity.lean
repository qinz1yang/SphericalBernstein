import Cartan.Lib.ClosedGaugeWeightedContraction
import Cartan.Lib.ClosedGaugeBochnerEstimates

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped InnerProductSpace
open Cartan.PhysicalChordGauge Cartan.PhysicalDistanceBochnerForms Cartan.ChordHeatAreaCalculus
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold Cartan.ClosedChartGreenFormula
open Cartan.ClosedGaugeProjectionJets Cartan.ClosedChartWeakBracket Cartan.ClosedGaugeWeightedContraction
open Cartan.ClosedGaugeBochnerEstimates

namespace Cartan.ClosedGaugeIntegratedIdentity

variable {amb half : ℕ} {surface : Set (Vec amb)} {distance test : Vec amb → ℝ} {point : Vec amb}

def weight (extn : Extension surface) (distance : Vec amb → ℝ) (scale trace : ℝ) (point : Vec amb) :=
  ‖extn.slope distance point‖ ^ 2 + (scale * distance point) ^ 2 + trace ^ 2

theorem weight_regular (extn : Extension surface) (reg : ContDiff ℝ 2 distance) (scale trace : ℝ) :
    ContDiff ℝ 1 (weight extn distance scale trace) :=
  (((extn.slope_regular reg).norm_sq ℝ).add ((contDiff_const.mul (reg.of_le (by decide))).pow 2)).add contDiff_const

theorem differential_slope (extn : Extension surface) (mem : point ∈ surface) (distance : Vec amb → ℝ) :
    fderiv ℝ distance point (extn.slope distance point) = ‖extn.slope distance point‖ ^ 2 := by
  rw [← inner_gradient_left, ← real_inner_self_eq_norm_sq]
  nth_rw 2 [Extension.slope]
  rw [extn.symmetric mem, extn.fixed mem (extn.slope_mem distance mem)]

theorem weight_flux (extn : Extension surface) (charts : ClosedCharts half surface) (mem : point ∈ surface)
    (reg : ContDiff ℝ 2 distance) (test : Vec amb → ℝ) (scale trace : ℝ) :
    let slope := extn.slope distance point
    fderiv ℝ (weight extn distance scale trace) point (tangentialGradient surface test point) =
      2 * fderiv ℝ test point (extn.proj point (fderiv ℝ (extn.slope distance) point slope)) +
      2 * scale ^ 2 * distance point * fderiv ℝ test point slope := by
  let slope := extn.slope distance point
  let dir := tangentialGradient surface test point
  let jac := fderiv ℝ (extn.slope distance) point
  have dirEq : dir = extn.proj point (gradient test point) := (extn.slope_eq test mem).symm
  have dirTan : dir ∈ tangentSpaceT surface point := Submodule.starProjection_apply_mem ..
  have first : ⟪slope, jac dir⟫_ℝ = fderiv ℝ test point (extn.proj point (jac slope)) := calc
    _ = ⟪jac dir, slope⟫_ℝ := real_inner_comm ..
    _ = ⟪jac slope, dir⟫_ℝ := extn.slope_symmetric charts mem reg dirTan (extn.slope_mem distance mem)
    _ = _ := by rw [dirEq, ← extn.symmetric mem, real_inner_comm, inner_gradient_left]
  have last : fderiv ℝ distance point dir = fderiv ℝ test point slope := by
    rw [← inner_gradient_left, dirEq, ← extn.symmetric mem, real_inner_comm, inner_gradient_left]; rfl
  have jet := ((((extn.slope_regular reg).differentiable (by decide) point).hasFDerivAt.norm_sq).add
    ((((reg.differentiable (by decide) point).hasFDerivAt.const_mul scale)).pow 2)).add_const (trace ^ 2)
  change HasFDerivAt (weight extn distance scale trace) _ point at jet
  change fderiv ℝ (weight extn distance scale trace) point dir = _
  rw [jet.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change 2 * ⟪slope, jac dir⟫_ℝ + (2 * (scale * distance point)) * (scale * fderiv ℝ distance point dir) = _
  rw [first, last]
  ring

theorem identity (charts : ClosedCharts half surface) (reg : ContDiff ℝ 2 distance)
    (testReg : ContDiff ℝ 2 test) (scale trace : ℝ) :
    (∫ point, density surface distance scale trace point * testLaplacian surface test point ∂areaMeasure half surface) =
      ∫ point, bochnerIntegrand surface distance test scale point ∂areaMeasure half surface := by
  obtain ⟨proj, projReg, projEq⟩ := ClosedChartProjectionExtension.exists_projection charts
  let extn : Extension surface := ⟨proj, projReg, projEq⟩
  let value := weight extn distance scale trace
  let area := areaMeasure half surface
  let flux := fun point => fderiv ℝ value point (tangentialGradient surface test point)
  let extra := fun point => distance point * tangentialDivergenceT surface (weightedSlope extn distance test) point +
    fderiv ℝ distance point (weightedSlope extn distance test point)
  have testOne : ContDiff ℝ 1 test := testReg.of_le (by decide)
  have valueReg : ContDiff ℝ 1 value := weight_regular extn reg scale trace
  have fluxInt : Integrable flux area := area_integrable charts ((valueReg.continuous_fderiv (by decide)).continuousOn.clm_apply
    ((tangent_basics.2 _ _ _ _ charts.2).2.clm_apply (gradient_contDiff_one testReg).continuous.continuousOn))
  obtain ⟨extraInt, extraZero⟩ := divergence_product_zero charts (weighted_regular extn reg testOne)
    (fun _ hp => weighted_mem extn distance test hp) (reg.of_le (by decide))
  change Integrable extra area at extraInt
  change ∫ point, extra point ∂area = 0 at extraZero
  obtain ⟨curvInt, curvZero⟩ := contraction_integral extn charts reg testOne
  have expansion (pos : Vec amb) (mem : pos ∈ surface) : bochnerIntegrand surface distance test scale pos =
      -flux pos + (2 * scale ^ 2) * extra pos - 2 * contraction extn distance test pos := by
    let slope := extn.slope distance pos
    have rem : gaussRemainder surface distance scale pos = gaussRemainder surface distance 0 pos + scale ^ 2 * ‖slope‖ ^ 2 := by
      simp only [gaussRemainder, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, slope, extn.slope_eq distance mem]
    have fluxEq := weight_flux extn charts mem reg test scale trace
    change flux pos = _ at fluxEq
    dsimp only [bochnerIntegrand, extra]
    rw [fluxEq, contraction_eq extn charts mem reg testOne, div_weighted extn charts mem reg testOne, rem,
      weightedSlope, map_smul, smul_eq_mul, differential_slope extn mem, ← extn.slope_eq distance mem]
    dsimp only [slope]
    ring
  calc
    _ = ∫ point, value point * testLaplacian surface test point ∂area := by
      apply integral_congr_ae
      filter_upwards [area_ae_mem charts] with point mem
      simp only [value, weight, density, gaugeEnergy, extn.slope_eq distance mem]
    _ = -(∫ point, flux point ∂area) := green charts valueReg testReg
    _ = ∫ point, -flux point + (2 * scale ^ 2) * extra point - 2 * contraction extn distance test point ∂area := by
      have negInt : Integrable (fun p => -flux p) area := fluxInt.neg
      have sumInt : Integrable (fun p => -flux p + (2 * scale ^ 2) * extra p) area := negInt.add (extraInt.const_mul _)
      rw [integral_sub sumInt (curvInt.const_mul (2 : ℝ)), integral_add negInt (extraInt.const_mul _),
        integral_neg, integral_const_mul, integral_const_mul, extraZero, curvZero]; ring
    _ = _ := integral_congr_ae ((area_ae_mem charts).mono fun point mem => (expansion point mem).symm)

end Cartan.ClosedGaugeIntegratedIdentity
